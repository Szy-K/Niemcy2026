/* Niemcy 2026 – planer wyjazdu.
   Dane miejsc są zaszyfrowane (AES-GCM; klucz wyprowadzany z hasła przez PBKDF2-SHA256).
   Po podaniu hasła klucz zostaje zapamiętany w localStorage, więc hasło wpisuje się tylko raz. */
(function () {
  'use strict';

  var LS_KEY = 'n26.key.v1';
  var LS_PREFS = 'n26.prefs.v1';
  var WALK_MAX_M = 2500; // powyżej tej odległości (trasa piesza) pokazujemy czas dojazdu autem

  var CATS = {
    zabytek:     { label: 'Zabytki i historia', chip: 'Zabytki', short: 'Zabytek', icon: 'castle', color: '#5d6d7e' },
    kosciol:     { label: 'Kościoły', chip: 'Kościoły', short: 'Kościół', icon: 'church', color: '#8e24aa' },
    muzeum:      { label: 'Muzea i wystawy', chip: 'Muzea', short: 'Muzeum', icon: 'bank', color: '#1e88e5' },
    widok:       { label: 'Punkty widokowe', chip: 'Widoki', short: 'Punkt widokowy', icon: 'binoculars', color: '#00897b' },
    jarmark:     { label: 'Jarmarki świąteczne', chip: 'Jarmarki', short: 'Jarmark świąteczny', icon: 'pine-tree', color: '#d32f2f' },
    iluminacje:  { label: 'Iluminacje i dekoracje świąteczne', chip: 'Iluminacje', short: 'Iluminacje świąteczne', icon: 'string-lights', color: '#1b2a4a', fg: '#ffd54f' },
    restauracja: { label: 'Restauracje i piwiarnie', chip: 'Restauracje', short: 'Restauracja', icon: 'silverware-fork-knife', color: '#ef6c00' },
    kawiarnia:   { label: 'Kawiarnie i słodkości', chip: 'Kawiarnie', short: 'Kawiarnia / słodkości', icon: 'coffee', color: '#795548' },
    przyroda:    { label: 'Parki i przyroda', chip: 'Przyroda', short: 'Przyroda', icon: 'tree', color: '#43a047' },
    rozrywka:    { label: 'Rozrywka i dla dzieci', chip: 'Rozrywka', short: 'Rozrywka', icon: 'ferris-wheel', color: '#f9a825', dark: true },
    wycieczka:   { label: 'Wycieczki – miasta w okolicy', chip: 'Wycieczki', short: 'Wycieczka', icon: 'city-variant', color: '#3949ab' }
  };
  var CAT_ORDER = Object.keys(CATS);
  function fgOf(c) { return c.fg || (c.dark ? '#3a2c00' : '#fff'); }
  // niemiecką nazwę pokazujemy tylko, gdy nie ma jej już w polskiej nazwie
  function showDe(p) { return !!p.name_de && norm(p.name).indexOf(norm(p.name_de)) === -1 && norm(p.name_de).indexOf(norm(p.name)) === -1; }
  var HOTEL_COLOR = '#e6007e';
  var PIN_PATH = 'M16 1C7.7 1 1 7.6 1 15.8c0 10.6 13.3 23.9 14.2 24.8a1.1 1.1 0 0 0 1.6 0C17.7 39.7 31 26.4 31 15.8 31 7.6 24.3 1 16 1z';

  var S = {
    data: null, cityId: null, city: null, places: [], byId: {},
    map: null, layer: null, trailLayer: null, meLayer: null, markers: {}, hotelMarker: null,
    showHotel: true, pref: 'me', me: null, meMarker: null, meCircle: null, geoWatch: null, geoDenied: false,
    pendingLocate: false, order: [], filters: null, panelSnapshot: '', skipFit: false, listTouched: false,
    lastDistUpdate: 0, distTimer: null
  };

  /* ---------------- narzędzia ---------------- */
  function $(s, el) { return (el || document).querySelector(s); }
  function $$(s, el) { return Array.prototype.slice.call((el || document).querySelectorAll(s)); }
  function esc(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
      return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c];
    });
  }
  function ico(name, cls) {
    return '<svg class="ico' + (cls ? ' ' + cls : '') + '" viewBox="0 0 24 24" aria-hidden="true"><path d="' + (window.ICONS[name] || '') + '"/></svg>';
  }
  function norm(s) {
    return String(s || '').toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g, '')
      .replace(/ł/g, 'l').replace(/ß/g, 'ss');
  }
  function haversine(a, b) {
    var R = 6371000, r = Math.PI / 180;
    var dLat = (b.lat - a.lat) * r, dLng = (b.lng - a.lng) * r;
    var s = Math.pow(Math.sin(dLat / 2), 2) + Math.cos(a.lat * r) * Math.cos(b.lat * r) * Math.pow(Math.sin(dLng / 2), 2);
    return 2 * R * Math.asin(Math.sqrt(s));
  }
  function fmtDist(m) {
    if (m == null || isNaN(m)) return '—';
    if (m < 950) return Math.max(10, Math.round(m / 10) * 10) + ' m';
    if (m < 9950) return (m / 1000).toFixed(1).replace('.', ',') + ' km';
    return Math.round(m / 1000) + ' km';
  }
  function fmtMin(sec) {
    var min = Math.max(1, Math.round(sec / 60));
    if (min < 60) return min + ' min';
    var h = Math.floor(min / 60), mm = min % 60;
    return mm ? h + ' h ' + (mm < 10 ? '0' : '') + mm + ' min' : h + ' h';
  }
  function ymd(d) {
    return d.getFullYear() + '-' + String(d.getMonth() + 1).padStart(2, '0') + '-' + String(d.getDate()).padStart(2, '0');
  }
  // Nawigację w całości robi Google Maps – tu tylko budujemy linki.
  function gmapsDest(p) {
    if (p.address) return (p.name_de ? p.name_de + ', ' : '') + p.address;
    return p.lat + ',' + p.lng;
  }
  function gmaps(dest, mode) {
    return 'https://www.google.com/maps/dir/?api=1&destination=' + encodeURIComponent(dest) + (mode ? '&travelmode=' + mode : '');
  }
  function navUrl(p, mode) {
    // wycieczki autem: prowadzimy od razu na polecany parking (współrzędne)
    if (mode === 'driving' && p.car_nav) return gmaps(p.car_nav.lat + ',' + p.car_nav.lng, mode);
    return gmaps(gmapsDest(p), mode);
  }
  function hotelUrl(mode) { var h = S.city.hotel; return gmaps(h.name + ', ' + h.address, mode); }
  function gmapsSearch(q) { return 'https://www.google.com/maps/search/?api=1&query=' + encodeURIComponent(q); }
  function linkify(escaped) {
    return escaped.replace(/(\+49[\d\s\/()-]{6,}\d)/g, function (m) {
      return '<a href="tel:' + m.replace(/[^\d+]/g, '') + '">' + m + '</a>';
    });
  }
  var toastTimer = null;
  function toast(msg, ms) {
    var t = $('#toast');
    t.textContent = msg; t.hidden = false;
    clearTimeout(toastTimer);
    toastTimer = setTimeout(function () { t.hidden = true; }, ms || 2800);
  }
  function loadPrefs() {
    try {
      var p = JSON.parse(localStorage.getItem(LS_PREFS) || '{}');
      if (typeof p.showHotel === 'boolean') S.showHotel = p.showHotel;
      if (p.pref === 'me' || p.pref === 'base') S.pref = p.pref;
    } catch (e) { /* brak dostępu do localStorage */ }
  }
  function savePrefs() {
    try { localStorage.setItem(LS_PREFS, JSON.stringify({ showHotel: S.showHotel, pref: S.pref })); } catch (e) { /* ignore */ }
  }

  /* ---------------- szyfrowanie ---------------- */
  function b64dec(s) {
    var bin = atob(s), out = new Uint8Array(bin.length);
    for (var i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }
  function b64enc(buf) {
    var bytes = new Uint8Array(buf), bin = '';
    for (var i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
    return btoa(bin);
  }
  function deriveBits(pw) {
    var E = window.TRIP_DATA_ENC;
    return crypto.subtle.importKey('raw', new TextEncoder().encode(pw), 'PBKDF2', false, ['deriveBits'])
      .then(function (base) {
        return crypto.subtle.deriveBits({ name: 'PBKDF2', salt: b64dec(E.salt), iterations: E.iter, hash: 'SHA-256' }, base, 256);
      });
  }
  function decrypt(bits) {
    var E = window.TRIP_DATA_ENC;
    return crypto.subtle.importKey('raw', bits, 'AES-GCM', false, ['decrypt'])
      .then(function (key) { return crypto.subtle.decrypt({ name: 'AES-GCM', iv: b64dec(E.iv) }, key, b64dec(E.ct)); })
      .then(function (pt) { return JSON.parse(new TextDecoder().decode(pt)); });
  }

  /* ---------------- ekrany ---------------- */
  function showOnly(id) {
    ['gate', 'choose', 'city'].forEach(function (s) { $('#' + s).hidden = s !== id; });
  }
  function fatal(msg) {
    showOnly('gate');
    $('#gate').innerHTML = '<div class="card fatal"><h2>Nie można otworzyć planera</h2><p>' + esc(msg) + '</p></div>';
  }
  function showGate() {
    showOnly('gate');
    setTimeout(function () { var pw = $('#pw'); if (pw) pw.focus(); }, 60);
  }
  function onGateSubmit(ev) {
    ev.preventDefault();
    var input = $('#pw'), btn = $('#gateBtn'), err = $('#gateErr');
    var pw = input.value.trim().toLowerCase(); // wielkość liter bez znaczenia
    if (!pw) return;
    btn.disabled = true; btn.textContent = 'Sprawdzam…'; err.hidden = true;
    var bitsRef;
    deriveBits(pw).then(function (bits) { bitsRef = bits; return decrypt(bits); })
      .then(function (data) {
        try { localStorage.setItem(LS_KEY, b64enc(bitsRef)); } catch (e) { /* tryb prywatny */ }
        S.data = data;
        input.value = '';
        afterUnlock();
      })
      .catch(function () { err.hidden = false; input.select(); })
      .then(function () { btn.disabled = false; btn.textContent = 'Wejdź'; });
  }
  function afterUnlock() {
    try { history.replaceState({}, ''); } catch (e) { /* ignore */ }
    $('#buildInfo').textContent = S.data.updated ? 'Aktualizacja treści: ' + S.data.updated : '';
    showChoose();
  }

  function showChoose() {
    stopGeo();
    if (S.map) S.map.closePopup();
    var today = ymd(new Date());
    $('#chooseList').innerHTML = S.data.order.map(function (id) {
      var c = S.data.cities[id];
      var now = today >= c.start && today <= c.end;
      return '<button type="button" class="city-card" data-city="' + id + '">' +
        '<span class="cc-bg" style="background-image:url(\'' + esc(c.cover || '') + '\')"></span>' +
        '<span class="cc-text"><span class="cc-name">' + esc(c.name) + '</span>' +
        '<span class="cc-dates">' + esc(c.dates_label) + '</span>' +
        '<span class="cc-hotel">' + ico('home') + ' ' + esc(c.hotel.name) + ' · wymeldowanie do ' + esc(c.hotel.checkout_time) + '</span></span>' +
        (now ? '<span class="cc-now">teraz</span>' : '') + '</button>';
    }).join('');
    showOnly('choose');
    window.scrollTo(0, 0);
  }

  /* ---------------- widok miasta ---------------- */
  function openCity(id, histMode) {
    var c = S.data.cities[id];
    if (!c) return;
    S.cityId = id; S.city = c; S.places = c.places; S.byId = {};
    c.places.forEach(function (p) {
      S.byId[p.id] = p;
      p._search = norm([p.name, p.name_de, CATS[p.category] ? CATS[p.category].label : ''].join(' '));
    });
    S.filters = { cats: {}, q: '', mak: false };
    CAT_ORDER.forEach(function (k) { S.filters.cats[k] = true; });
    S.listTouched = false;
    try {
      if (histMode === 'push') history.pushState({ n26: id }, '');
      else if (histMode === 'replace') history.replaceState({ n26: id }, '');
    } catch (e) { /* ignore */ }

    showOnly('city');
    window.scrollTo(0, 0);
    $('#cityName').textContent = c.name;
    $('#cityDates').textContent = c.dates_label;
    document.title = c.name + ' – Niemcy 2026';
    renderBase();
    renderLegend();
    renderSwitch();
    initMap();
    hideTrail();
    $('#fpanel').hidden = true;
    buildMarkers();
    computeDistances();
    S.order = sortedIds();
    renderList();
    applyFilters();
    fitInitial();
    startGeo();
    setHeadH();
  }

  function renderBase() {
    var h = S.city.hotel;
    var today = ymd(new Date());
    var alert = '';
    if (today === S.city.end) alert = '<div class="alert">' + ico('alert-circle-outline') + ' Dziś wymeldowanie – do godz. ' + esc(h.checkout_time) + '!</div>';
    $('#basebar').innerHTML = alert +
      '<div class="base-row"><span class="base-ico">' + ico('home') + '</span>' +
      '<div class="base-main"><b>' + esc(h.name) + '</b> <span class="addr">· ' + esc(h.address.split(',')[0]) + '</span>' +
      '<span class="stay">Zameldowanie ' + esc(h.checkin_label) + ' · <span class="checkout">Wymeldowanie ' + esc(h.checkout_label) + '</span></span>' +
      '<span class="me-dist" id="meDist" hidden></span></div>' +
      '<div class="base-nav">' +
      '<a class="btn" href="' + hotelUrl('walking') + '" target="_blank" rel="noopener" title="Do bazy pieszo – Google Maps" aria-label="Nawiguj do bazy pieszo (Google Maps)">' + ico('walk') + '</a>' +
      '<a class="btn" href="' + hotelUrl('driving') + '" target="_blank" rel="noopener" title="Do bazy autem – Google Maps" aria-label="Nawiguj do bazy autem (Google Maps)">' + ico('car') + '</a>' +
      '</div></div>';
    updateMeDist();
  }
  function updateMeDist() {
    var el = $('#meDist');
    if (!el || !S.city) return;
    if (S.me) { el.textContent = 'Jesteś ' + fmtDist(haversine(S.me, S.city.hotel)) + ' od bazy (w linii prostej)'; el.hidden = false; }
    else el.hidden = true;
  }

  function renderSwitch() {
    var other = S.data.order.filter(function (id) { return id !== S.cityId; })[0];
    var c = S.data.cities[other];
    $('#switchCity').innerHTML = '<button type="button" class="switch-btn" data-city="' + other + '">' + ico('swap-horizontal') +
      '<span><small>Przełącz na</small><b>' + esc(c.name) + '</b><small>' + esc(c.dates_label) + '</small></span></button>';
  }

  function countByCat() {
    var n = {};
    S.places.forEach(function (p) { n[p.category] = (n[p.category] || 0) + 1; });
    return n;
  }
  function presentCats() {
    var n = countByCat();
    return CAT_ORDER.filter(function (k) { return n[k]; });
  }

  /* ---------------- pinezki ---------------- */
  function pinSvg(cat, mak, cls, w, h) {
    var c = CATS[cat], fg = fgOf(c);
    return '<svg class="' + (cls || '') + '" viewBox="0 0 32 42" width="' + (w || 30) + '" height="' + (h || 40) + '" aria-hidden="true">' +
      '<path d="' + PIN_PATH + '" fill="' + c.color + '" stroke="#fff" stroke-width="2"/>' +
      '<g transform="translate(7 6.5) scale(.75)"><path d="' + window.ICONS[c.icon] + '" fill="' + fg + '"/></g>' +
      (mak ? '<circle cx="26" cy="6" r="6" fill="#ffc400" stroke="#fff" stroke-width="1.5"/>' +
        '<g transform="translate(21.2 1.2) scale(.4)"><path d="' + window.ICONS.star + '" fill="#5a3b00"/></g>' : '') +
      '</svg>';
  }
  function hotelSvg(cls, w, h) {
    return '<svg class="' + (cls || '') + '" viewBox="0 0 32 42" width="' + (w || 40) + '" height="' + (h || 52) + '" aria-hidden="true">' +
      '<path d="' + PIN_PATH + '" fill="' + HOTEL_COLOR + '" stroke="#fff" stroke-width="2.2"/>' +
      '<g transform="translate(6 5.5) scale(.833)"><path d="' + window.ICONS.home + '" fill="#fff"/></g></svg>';
  }
  function pinIcon(p) {
    return L.divIcon({ className: 'pin', html: pinSvg(p.category, p.maklowicz), iconSize: [30, 40], iconAnchor: [15, 39], popupAnchor: [0, -34] });
  }

  /* ---------------- mapa ---------------- */
  var ToolCtl = null, FilterCtl = null;
  function defineControls() {
    ToolCtl = L.Control.extend({
      options: { position: 'topleft' },
      onAdd: function () {
        var d = L.DomUtil.create('div', 'leaflet-bar tool-ctl');
        d.innerHTML =
          '<a href="#" role="button" data-c="locate" title="Pokaż moją lokalizację" aria-label="Pokaż moją lokalizację">' + ico('crosshairs-gps') + '</a>' +
          '<a href="#" role="button" data-c="fit" title="Pokaż wszystkie miejsca" aria-label="Pokaż wszystkie miejsca">' + ico('fit-to-screen') + '</a>' +
          '<a href="#" role="button" data-c="hotel" title="Pokaż / ukryj bazę (nocleg)" aria-label="Pokaż lub ukryj bazę">' + ico('home') + '</a>';
        L.DomEvent.disableClickPropagation(d);
        L.DomEvent.disableScrollPropagation(d);
        d.addEventListener('click', function (e) {
          e.preventDefault();
          var a = e.target.closest('a[data-c]');
          if (a) onTool(a.dataset.c);
        });
        return d;
      }
    });
    FilterCtl = L.Control.extend({
      options: { position: 'topright' },
      onAdd: function () {
        var d = L.DomUtil.create('div', 'filter-ctl');
        d.innerHTML = '<button type="button" class="filter-btn" id="filterBtn" aria-expanded="false" aria-controls="fpanel">' +
          ico('filter-variant') + '<span>Filtry</span><b class="fbadge" id="fbadge" hidden></b></button>';
        L.DomEvent.disableClickPropagation(d);
        L.DomEvent.disableScrollPropagation(d);
        d.querySelector('button').addEventListener('click', function () { togglePanel(); });
        return d;
      }
    });
  }
  function toolBtn(name) { return $('.tool-ctl a[data-c="' + name + '"]'); }

  function initMap() {
    if (S.map) { S.map.invalidateSize(); return; }
    defineControls();
    var map = L.map('map', { zoomControl: true, zoomSnap: 0.5, wheelPxPerZoomLevel: 90, tapTolerance: 20 });
    map.attributionControl.setPrefix('<a href="https://leafletjs.com" target="_blank" rel="noopener">Leaflet</a>');
    L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png', {
      maxZoom: 19,
      attribution: '© <a href="https://www.openstreetmap.org/copyright" target="_blank" rel="noopener">OpenStreetMap</a>'
    }).addTo(map);
    L.control.scale({ imperial: false, position: 'bottomleft', maxWidth: 90 }).addTo(map);
    new ToolCtl().addTo(map);
    new FilterCtl().addTo(map);
    S.trailLayer = L.layerGroup().addTo(map);
    S.layer = L.layerGroup().addTo(map);
    S.meLayer = L.layerGroup().addTo(map);
    map.on('popupopen', function (e) {
      var el = e.popup.getElement();
      if (!el) return;
      $$('[data-act]', el).forEach(function (b) {
        b.addEventListener('click', function (ev) {
          ev.preventDefault();
          var id = b.dataset.id;
          if (b.dataset.act === 'details') { map.closePopup(); showInList(id); }
          else if (b.dataset.act === 'trail') { map.closePopup(); showTrail(id); }
        });
      });
    });
    S.map = map;
    var zoomClass = function () {
      var z = map.getZoom(), el = map.getContainer();
      el.classList.toggle('z-low', z < 14.5);
      el.classList.toggle('z-mid', z >= 14.5 && z < 15.5);
    };
    map.on('zoomend', zoomClass);
    zoomClass();
    window.addEventListener('resize', function () { setHeadH(); });
  }

  function buildMarkers() {
    S.layer.clearLayers();
    S.markers = {};
    S.places.forEach(function (p) {
      var m = L.marker([p.lat, p.lng], { icon: pinIcon(p), title: p.name, alt: p.name, riseOnHover: true });
      m.bindPopup(function () { return popupHtml(p); }, { maxWidth: 290, minWidth: 230, autoPanPaddingTopLeft: [50, 60], autoPanPaddingBottomRight: [20, 30] });
      S.markers[p.id] = m;
    });
    if (S.hotelMarker) S.hotelMarker.remove();
    var h = S.city.hotel;
    S.hotelMarker = L.marker([h.lat, h.lng], {
      icon: L.divIcon({ className: 'pin', html: hotelSvg(), iconSize: [40, 52], iconAnchor: [20, 51], popupAnchor: [0, -46] }),
      zIndexOffset: 1000, title: 'Baza: ' + h.name, alt: 'Baza: ' + h.name
    });
    S.hotelMarker.bindPopup(function () { return hotelPopupHtml(); }, { maxWidth: 290, minWidth: 230 });
    if (S.showHotel) S.hotelMarker.addTo(S.map);
    updateHotelBtn();
  }

  function travelText(p) {
    var r = p.route;
    if (!r) return '';
    if (r.walk_m != null && r.walk_m <= WALK_MAX_M) return ico('walk') + ' ' + fmtMin(r.walk_s);
    if (r.car_s != null) return ico('car') + ' ' + fmtMin(r.car_s);
    return '';
  }

  function popupHtml(p) {
    var c = CATS[p.category];
    var meta = ['<span>' + ico('home') + ' ' + fmtDist(haversine(S.city.hotel, p)) + '</span>'];
    var t = travelText(p);
    if (t) meta.push('<span>' + t + '</span>');
    if (S.me) meta.push('<span>' + ico('crosshairs-gps') + ' ' + fmtDist(haversine(S.me, p)) + ' od Ciebie</span>');
    return '<div class="pp">' +
      '<div class="pp-cat" style="color:' + (c.dark ? '#9a6b00' : c.color) + '">' + ico(c.icon) + ' ' + esc(c.short) + '</div>' +
      '<div class="pp-name">' + esc(p.name) + '</div>' +
      (showDe(p) ? '<div class="pp-de">' + esc(p.name_de) + '</div>' : '') +
      (p.maklowicz ? '<div class="pp-mak">' + ico('star') + ' Makłowicz polecał w filmie</div>' : '') +
      '<div class="pp-meta">' + meta.join('') + '</div>' +
      (p.short ? '<p class="pp-desc">' + esc(p.short) + '</p>' : '') +
      '<div class="pp-act">' +
      '<button type="button" class="btn btn-primary" data-act="details" data-id="' + p.id + '">' + ico('arrow-down') + ' Szczegóły</button>' +
      (p.trail ? '<button type="button" class="btn" data-act="trail" data-id="' + p.id + '" title="Pokaż trasę" aria-label="Pokaż trasę">' + ico('map-marker-path') + '</button>' : '') +
      '<a class="btn" href="' + navUrl(p, 'walking') + '" target="_blank" rel="noopener" title="Nawiguj pieszo (Google Maps)" aria-label="Nawiguj pieszo">' + ico('walk') + '</a>' +
      '<a class="btn" href="' + navUrl(p, 'driving') + '" target="_blank" rel="noopener" title="Nawiguj autem (Google Maps)" aria-label="Nawiguj autem">' + ico('car') + '</a>' +
      '</div></div>';
  }
  function hotelPopupHtml() {
    var h = S.city.hotel;
    return '<div class="pp">' +
      '<div class="pp-cat" style="color:' + HOTEL_COLOR + '">' + ico('home') + ' Baza (nocleg)</div>' +
      '<div class="pp-name">' + esc(h.name) + '</div>' +
      '<div class="pp-de">' + esc(h.address) + '</div>' +
      '<div class="pp-meta"><span>Zameldowanie: ' + esc(h.checkin_label) + '</span><span><b style="color:#b3141f">Wymeldowanie: ' + esc(h.checkout_label) + '</b></span></div>' +
      (S.me ? '<div class="pp-meta"><span>' + ico('crosshairs-gps') + ' ' + fmtDist(haversine(S.me, h)) + ' od Ciebie</span></div>' : '') +
      '<div class="pp-act">' +
      '<a class="btn btn-primary" href="' + hotelUrl('walking') + '" target="_blank" rel="noopener">' + ico('walk') + ' Pieszo</a>' +
      '<a class="btn btn-primary" href="' + hotelUrl('driving') + '" target="_blank" rel="noopener">' + ico('car') + ' Autem</a>' +
      '</div></div>';
  }

  function onTool(name) {
    if (name === 'locate') {
      if (S.me) { S.map.setView([S.me.lat, S.me.lng], Math.max(S.map.getZoom(), 16)); }
      else if (!('geolocation' in navigator)) toast('Ta przeglądarka nie udostępnia lokalizacji.');
      else if (S.geoDenied) toast('Brak zgody na lokalizację – włącz ją w ustawieniach przeglądarki dla tej strony i odśwież.', 4500);
      else { S.pendingLocate = true; startGeo(true); toast('Ustalam Twoją lokalizację…'); }
    } else if (name === 'fit') {
      fitAll();
    } else if (name === 'hotel') {
      S.showHotel = !S.showHotel;
      if (S.showHotel) S.hotelMarker.addTo(S.map); else S.hotelMarker.remove();
      updateHotelBtn();
      savePrefs();
      toast(S.showHotel ? 'Baza widoczna na mapie' : 'Baza ukryta na mapie', 1600);
    }
  }
  function updateHotelBtn() {
    var b = toolBtn('hotel');
    if (!b) return;
    b.classList.toggle('on', S.showHotel);
    b.classList.toggle('off', !S.showHotel);
    b.title = S.showHotel ? 'Ukryj bazę (nocleg)' : 'Pokaż bazę (nocleg)';
  }

  function visiblePoints() {
    var pts = S.places.filter(function (p) { return S.layer.hasLayer(S.markers[p.id]); })
      .map(function (p) { return [p.lat, p.lng]; });
    if (S.showHotel) pts.push([S.city.hotel.lat, S.city.hotel.lng]);
    return pts;
  }
  function fitAll() {
    var pts = visiblePoints();
    if (!pts.length) return;
    if (pts.length === 1) { S.map.setView(pts[0], 16); return; }
    S.map.fitBounds(L.latLngBounds(pts), { padding: [40, 40], maxZoom: 16 });
  }
  function fitInitial() {
    var h = S.city.hotel, radius = S.city.initial_radius_m || 2500;
    var pts = S.places.filter(function (p) { return haversine(h, p) <= radius; }).map(function (p) { return [p.lat, p.lng]; });
    pts.push([h.lat, h.lng]);
    S.map.fitBounds(L.latLngBounds(pts), { padding: [28, 28], maxZoom: 16 });
  }
  function bounce(id) {
    var m = S.markers[id], el = m && m.getElement();
    if (!el) return;
    el.classList.remove('hl'); void el.offsetWidth; el.classList.add('hl');
  }
  function focusOnMap(id) {
    var p = S.byId[id], m = S.markers[id];
    if (!p) return;
    window.scrollTo({ top: 0, behavior: 'smooth' });
    if (!S.layer.hasLayer(m)) S.layer.addLayer(m);
    S.map.setView([p.lat, p.lng], Math.max(S.map.getZoom(), 16), { animate: true });
    setTimeout(function () { m.openPopup(); bounce(id); }, 450);
  }

  /* ---------------- trasy spacerowe ---------------- */
  function showTrail(id) {
    var p = S.byId[id];
    if (!p || !p.trail) return;
    S.trailLayer.clearLayers();
    var line = L.polyline(p.trail, { color: '#1f3a66', weight: 5, opacity: 0.9, dashArray: '2 9', lineCap: 'round', interactive: false });
    var start = L.circleMarker(p.trail[0], { radius: 7, color: '#fff', weight: 3, fillColor: '#2e7d32', fillOpacity: 1 }).bindTooltip('Start trasy', { direction: 'top', offset: [0, -6] });
    var end = L.circleMarker(p.trail[p.trail.length - 1], { radius: 7, color: '#fff', weight: 3, fillColor: '#b3141f', fillOpacity: 1 }).bindTooltip('Koniec trasy', { direction: 'top', offset: [0, -6] });
    S.trailLayer.addLayer(line).addLayer(start).addLayer(end);
    var chip = $('#trailChip');
    chip.innerHTML = ico('map-marker-path') + '<span>' + esc(p.name) + (p.trail_km ? ' · ' + esc(p.trail_km) : '') + '</span>' +
      (p.trail_url ? '<a class="tc-go" href="' + esc(p.trail_url) + '" target="_blank" rel="noopener" title="Prowadź tą trasą w Google Maps" aria-label="Prowadź tą trasą w Google Maps">' + ico('walk') + '</a>' : '') +
      '<button type="button" aria-label="Ukryj trasę" title="Ukryj trasę">' + ico('close') + '</button>';
    chip.hidden = false;
    window.scrollTo({ top: 0, behavior: 'smooth' });
    S.map.fitBounds(line.getBounds(), { padding: [34, 34] });
  }
  function hideTrail() {
    if (S.trailLayer) S.trailLayer.clearLayers();
    $('#trailChip').hidden = true;
  }

  /* ---------------- filtry ---------------- */
  function filterKey() {
    return CAT_ORDER.filter(function (k) { return S.filters.cats[k]; }).join(',') + '|' + S.filters.q + '|' + S.filters.mak;
  }
  function matches(p) {
    var f = S.filters;
    if (!f.cats[p.category]) return false;
    if (f.mak && !p.maklowicz) return false;
    if (f.q && p._search.indexOf(norm(f.q).trim()) === -1) return false;
    return true;
  }
  function activeFilterCount() {
    var hidden = presentCats().some(function (k) { return !S.filters.cats[k]; });
    return (hidden ? 1 : 0) + (S.filters.q ? 1 : 0) + (S.filters.mak ? 1 : 0);
  }
  function applyFilters() {
    var n = 0;
    S.places.forEach(function (p) {
      var ok = matches(p), m = S.markers[p.id];
      if (ok) { n++; if (!S.layer.hasLayer(m)) S.layer.addLayer(m); }
      else if (S.layer.hasLayer(m)) { m.closePopup(); S.layer.removeLayer(m); }
      var row = document.getElementById('row-' + p.id);
      if (row) row.hidden = !ok;
    });
    var active = activeFilterCount();
    var badge = $('#fbadge'), fbtn = $('#filterBtn');
    if (badge) { badge.textContent = active; badge.hidden = !active; }
    if (fbtn) fbtn.classList.toggle('active', !!active);
    $('#placeCount').textContent = active ? n + ' z ' + S.places.length : String(S.places.length);
    var note = $('#filterNote');
    if (active) {
      note.innerHTML = '<span>Filtr: pokazano ' + n + ' z ' + S.places.length + '</span><button type="button" class="link-btn" data-f="reset">Wyczyść filtry</button>';
      note.hidden = false;
    } else note.hidden = true;
    var empty = $('#emptyList');
    if (!n && !empty) $('#plist').insertAdjacentHTML('afterend', '<p id="emptyList" class="empty-list">Żadne miejsce nie pasuje do filtrów.</p>');
    else if (n && empty) empty.remove();
    var fc = $('#fpCount');
    if (fc) fc.textContent = n;
    setHeadH();
  }
  function resetFilters() {
    CAT_ORDER.forEach(function (k) { S.filters.cats[k] = true; });
    S.filters.q = ''; S.filters.mak = false;
    applyFilters();
  }

  function chipHtml(k, n) {
    var c = CATS[k];
    return '<button type="button" class="chip" data-cat="' + k + '" aria-pressed="' + !!S.filters.cats[k] + '">' +
      '<span class="dot" style="background:' + c.color + ';color:' + fgOf(c) + '">' + ico(c.icon) + '</span>' +
      esc(c.chip || c.label) + ' <span class="n">' + n + '</span></button>';
  }
  function renderPanel() {
    var counts = countByCat();
    var hasMak = S.places.some(function (p) { return p.maklowicz; });
    $('#fpanel').innerHTML =
      '<div class="fp-head"><h3>Filtry</h3><button type="button" class="icon-btn" data-f="close" aria-label="Zamknij filtry">' + ico('close') + '</button></div>' +
      '<div class="fp-search">' + ico('magnify') +
      '<input id="fq" type="search" placeholder="Szukaj po nazwie…" autocomplete="off" enterkeyhint="search" aria-label="Szukaj miejsca po nazwie" value="' + esc(S.filters.q) + '">' +
      '<button type="button" class="icon-btn clear" data-f="clearq" aria-label="Wyczyść wyszukiwanie"' + (S.filters.q ? '' : ' hidden') + '>' + ico('close') + '</button></div>' +
      '<ul class="sugg" id="sugg" hidden></ul>' +
      '<div class="fp-sec"><div class="fp-sec-head"><span>Kategorie</span><span class="btns">' +
      '<button type="button" class="link-btn" data-f="all">Wszystkie</button><button type="button" class="link-btn" data-f="none">Żadna</button></span></div>' +
      '<div class="chips">' + presentCats().map(function (k) { return chipHtml(k, counts[k]); }).join('') + '</div></div>' +
      (hasMak ? '<div class="fp-sec"><div class="chips"><button type="button" class="chip mak" data-f="mak" aria-pressed="' + S.filters.mak + '"><span class="dot">' + ico('star') + '</span>Tylko polecane przez Makłowicza</button></div></div>' : '') +
      '<div class="fp-foot"><button type="button" class="btn" data-f="reset">Wyczyść</button>' +
      '<button type="button" class="btn btn-primary" data-f="close"><span>Pokaż (<b id="fpCount"></b>)</span></button></div>';
    renderSugg();
    applyFilters();
  }
  function togglePanel(open) {
    var panel = $('#fpanel');
    var willOpen = open == null ? panel.hidden : open;
    var btn = $('#filterBtn');
    if (willOpen) {
      S.panelSnapshot = filterKey();
      S.skipFit = false;
      S.map.closePopup();
      renderPanel();
      panel.hidden = false;
      if (btn) btn.setAttribute('aria-expanded', 'true');
    } else {
      panel.hidden = true;
      if (btn) btn.setAttribute('aria-expanded', 'false');
      if (!S.skipFit && filterKey() !== S.panelSnapshot) fitAll();
      S.skipFit = false;
    }
  }
  function refreshChips() {
    $$('#fpanel [data-cat]').forEach(function (ch) { ch.setAttribute('aria-pressed', String(!!S.filters.cats[ch.dataset.cat])); });
  }
  function queryMatches(q) {
    var nq = norm(q).trim();
    if (!nq) return [];
    return S.places.filter(function (p) { return p._search.indexOf(nq) !== -1; });
  }
  function renderSugg() {
    var ul = $('#sugg');
    if (!ul) return;
    var q = S.filters.q;
    if (!q) { ul.hidden = true; ul.innerHTML = ''; return; }
    var list = queryMatches(q).slice(0, 8);
    ul.innerHTML = list.length ? list.map(function (p) {
      var c = CATS[p.category];
      return '<li><button type="button" data-f="pick" data-id="' + p.id + '"><span class="mini" style="background:' + c.color + ';color:' + fgOf(c) + '">' + ico(c.icon) + '</span>' +
        '<span><span class="s-name">' + esc(p.name) + '</span><span class="s-sub">' + esc(c.short) + ' · ' + fmtDist(haversine(S.city.hotel, p)) + ' od bazy</span></span></button></li>';
    }).join('') : '<li class="empty">Brak miejsc o takiej nazwie</li>';
    ul.hidden = false;
  }
  function setQuery(q) {
    S.filters.q = q;
    var clr = $('#fpanel .clear');
    if (clr) clr.hidden = !q;
    renderSugg();
    applyFilters();
  }
  function pickPlace(id) {
    var p = S.byId[id];
    if (!p) return;
    S.filters.q = p.name;
    S.filters.cats[p.category] = true;
    if (S.filters.mak && !p.maklowicz) S.filters.mak = false;
    applyFilters();
    S.skipFit = true;
    togglePanel(false);
    S.map.setView([p.lat, p.lng], 17, { animate: true });
    setTimeout(function () { S.markers[id].openPopup(); bounce(id); }, 400);
  }
  function wirePanel() {
    var panel = $('#fpanel');
    panel.addEventListener('click', function (e) {
      var chip = e.target.closest('[data-cat]');
      if (chip) {
        var k = chip.dataset.cat;
        S.filters.cats[k] = !S.filters.cats[k];
        chip.setAttribute('aria-pressed', String(S.filters.cats[k]));
        applyFilters();
        return;
      }
      var b = e.target.closest('[data-f]');
      if (!b) return;
      switch (b.dataset.f) {
        case 'close': togglePanel(false); break;
        case 'all': CAT_ORDER.forEach(function (k) { S.filters.cats[k] = true; }); refreshChips(); applyFilters(); break;
        case 'none': CAT_ORDER.forEach(function (k) { S.filters.cats[k] = false; }); refreshChips(); applyFilters(); break;
        case 'mak': S.filters.mak = !S.filters.mak; b.setAttribute('aria-pressed', String(S.filters.mak)); applyFilters(); break;
        case 'clearq': $('#fq').value = ''; setQuery(''); $('#fq').focus(); break;
        case 'reset': resetFilters(); renderPanel(); break;
        case 'pick': pickPlace(b.dataset.id); break;
      }
    });
    panel.addEventListener('input', function (e) { if (e.target.id === 'fq') setQuery(e.target.value); });
    panel.addEventListener('keydown', function (e) {
      if (e.target.id === 'fq' && e.key === 'Enter') {
        e.preventDefault();
        var m = queryMatches(S.filters.q);
        if (m.length === 1) pickPlace(m[0].id);
        else { e.target.blur(); togglePanel(false); }
      }
    });
  }

  /* ---------------- legenda ---------------- */
  function renderLegend() {
    var items = presentCats().map(function (k) {
      return '<div class="lg-item">' + pinSvg(k, false, 'pinsvg', 22, 29) + '<span>' + esc(CATS[k].label) + '</span></div>';
    });
    items.push('<div class="lg-item">' + hotelSvg('pinsvg', 22, 29) + '<span>Baza (nocleg)</span></div>');
    items.push('<div class="lg-item"><span class="lg-me"></span><span>Twoja lokalizacja</span></div>');
    if (S.places.some(function (p) { return p.maklowicz; })) items.push('<div class="lg-item"><span class="lg-star">' + ico('star') + '</span><span>Makłowicz polecał w filmie</span></div>');
    if (S.places.some(function (p) { return p.trail; })) items.push('<div class="lg-item"><span class="lg-trail"></span><span>Trasa spaceru</span></div>');
    items.push('<div class="lg-note">Przyciski na mapie: ' + ico('crosshairs-gps') + ' moja lokalizacja, ' + ico('fit-to-screen') + ' pokaż wszystko (także wycieczki za miasto), ' + ico('home') + ' pokaż/ukryj bazę.</div>');
    $('#legendBody').innerHTML = items.join('');
  }

  /* ---------------- lista („tabela”) ---------------- */
  function effMode() { return S.pref === 'me' && S.me ? 'me' : 'base'; }
  function refPoint() { return effMode() === 'me' ? S.me : S.city.hotel; }
  function computeDistances() {
    var r = refPoint();
    S.places.forEach(function (p) { p._d = haversine(r, p); });
  }
  function sortedIds() {
    return S.places.slice().sort(function (a, b) {
      return (a._d - b._d) || a.name.localeCompare(b.name, 'pl');
    }).map(function (p) { return p.id; });
  }
  function markStale() {
    $('#resortBtn').classList.toggle('stale', sortedIds().join('|') !== S.order.join('|'));
  }
  function rowHtml(p) {
    var c = CATS[p.category];
    var sub = [esc(c.short)];
    if (p.maklowicz) sub.push('<span class="mk">★ Makłowicz</span>');
    if (showDe(p)) sub.push(esc(p.name_de));
    return '<li class="prow" id="row-' + p.id + '" data-id="' + p.id + '">' +
      '<button type="button" class="prow-head" aria-expanded="false" aria-controls="body-' + p.id + '">' +
      '<span class="mini" style="background:' + c.color + ';color:' + fgOf(c) + '">' + ico(c.icon) +
      (p.maklowicz ? '<span class="star">' + ico('star') + '</span>' : '') + '</span>' +
      '<span class="prow-main"><span class="prow-name">' + esc(p.name) + '</span><span class="prow-sub">' + sub.join(' · ') + '</span></span>' +
      '<span class="prow-dist"><b data-d></b><small data-t></small></span>' + ico('chevron-down', 'chev') +
      '</button><div class="prow-body" id="body-' + p.id + '" hidden></div></li>';
  }
  function renderList() {
    $('#plist').innerHTML = S.order.map(function (id) { return rowHtml(S.byId[id]); }).join('');
    updateDistTexts();
  }
  function updateDistTexts() {
    computeDistances();
    var mode = effMode();
    S.places.forEach(function (p) {
      var row = document.getElementById('row-' + p.id);
      if (!row) return;
      $('[data-d]', row).textContent = fmtDist(p._d);
      $('[data-t]', row).innerHTML = mode === 'base' ? travelText(p) : 'od Ciebie';
    });
    $$('.seg button').forEach(function (b) { b.classList.toggle('on', b.dataset.mode === mode); });
    markStale();
  }
  function resort(silent) {
    computeDistances();
    S.order = sortedIds();
    var ul = $('#plist');
    S.order.forEach(function (id) { ul.appendChild(document.getElementById('row-' + id)); });
    markStale();
    if (!silent) toast('Posortowano wg odległości ' + (effMode() === 'me' ? 'od Ciebie' : 'od bazy'), 1800);
  }
  function setPref(mode) {
    if (mode === 'me' && !S.me) {
      if (!('geolocation' in navigator)) { toast('Ta przeglądarka nie udostępnia lokalizacji.'); return; }
      if (S.geoDenied) { toast('Brak zgody na lokalizację – włącz ją w ustawieniach przeglądarki dla tej strony i odśwież.', 4500); return; }
      S.pref = 'me'; savePrefs(); startGeo(true);
      toast('Ustalam Twoją lokalizację…');
      return;
    }
    S.pref = mode; savePrefs();
    updateDistTexts();
  }

  function bodyHtml(p) {
    var c = CATS[p.category];
    function fact(icon, label, val, cls, raw) {
      if (!val) return '';
      return '<div class="fact' + (cls ? ' ' + cls : '') + '">' + ico(icon) + '<dt>' + label + '</dt><dd>' + (raw ? val : linkify(esc(val))) + '</dd></div>';
    }
    var r = p.route, route = [];
    if (r && r.walk_m != null && r.walk_m <= 6000) route.push(ico('walk') + ' ' + fmtDist(r.walk_m) + ' · ' + fmtMin(r.walk_s));
    if (r && r.car_s != null && (r.walk_m == null || r.walk_m > 1200)) route.push(ico('car') + ' ' + fmtDist(r.car_m) + ' · ' + fmtMin(r.car_s));
    var photo = p.photo ? '<figure class="ph"><img src="' + esc(p.photo.src) + '" alt="' + esc(p.name) + '" loading="lazy" decoding="async" width="' + p.photo.w + '" height="' + p.photo.h + '">' +
      '<figcaption>Fot. ' + esc(p.photo.author || 'nieznany autor') + ', <a href="' + esc(p.photo.page) + '" target="_blank" rel="noopener">Wikimedia Commons</a>' +
      (p.photo.license ? ', ' + (p.photo.license_url ? '<a href="' + esc(p.photo.license_url) + '" target="_blank" rel="noopener">' + esc(p.photo.license) + '</a>' : esc(p.photo.license)) : '') +
      '</figcaption></figure>' : '';
    var mak = p.maklowicz ? '<div class="mak-box">' + ico('star') + ' Makłowicz polecał w filmie' +
      (p.video ? ' <a href="' + esc(p.video) + '" target="_blank" rel="noopener">' + ico('youtube') + ' obejrzyj odcinek</a>' : '') + '</div>' :
      (p.video ? '<p class="vid-link"><a href="' + esc(p.video) + '" target="_blank" rel="noopener">' + ico('youtube') + ' Odcinek Makłowicza o tym mieście (YouTube)</a></p>' : '');
    var nav = '<div class="nav-lbl">' + ico('navigation-variant') + ' Prowadź w Google Maps:</div><div class="actions">' +
      '<a class="btn btn-primary" href="' + navUrl(p, 'walking') + '" target="_blank" rel="noopener">' + ico('walk') + ' Pieszo</a>' +
      '<a class="btn btn-primary" href="' + navUrl(p, 'driving') + '" target="_blank" rel="noopener">' + ico('car') + (p.car_nav ? ' Autem – na parking' : ' Autem') + '</a>' +
      (p.trail_url ? '<a class="btn btn-primary btn-trail" href="' + esc(p.trail_url) + '" target="_blank" rel="noopener">' + ico('map-marker-path') + ' Cała trasa spaceru (pieszo)</a>' : '') +
      '</div>';
    var more = [];
    if (p.website) more.push('<a class="btn" href="' + esc(p.website) + '" target="_blank" rel="noopener">' + ico('web') + ' Strona www</a>');
    more.push('<button type="button" class="btn" data-act="map">' + ico('map') + ' Pokaż na mapie</button>');
    if (p.trail) more.push('<button type="button" class="btn btn-trail" data-act="trail">' + ico('map-marker-path') + ' Pokaż trasę spaceru na mapie</button>');
    return photo + mak + '<p class="desc">' + esc(p.description) + '</p>' +
      '<dl class="facts">' +
      fact('calendar-star', esc(S.city.holiday_label || 'W naszym terminie'), p.holiday, 'hol wide') +
      fact('clock-outline', 'Godziny otwarcia', p.hours) +
      fact('cash', 'Ceny', p.price) +
      fact('phone', 'Rezerwacja', p.reservation) +
      fact('timer-sand', 'Ile czasu', p.time_needed) +
      fact('home-map-marker', 'Z bazy', route.join(' &nbsp; '), '', true) +
      fact('train', 'Komunikacja', p.transit) +
      fact('parking', 'Parking', p.parking, p.car_nav ? 'wide' : '') +
      fact('map-marker', 'Adres', p.address) +
      fact('lightbulb-on-outline', 'Wskazówka', p.tip, 'tip wide') +
      '</dl>' + nav + '<div class="actions more">' + more.join('') + '</div>';
  }
  function toggleRow(id, open) {
    var row = document.getElementById('row-' + id);
    if (!row) return;
    var head = $('.prow-head', row), body = $('.prow-body', row);
    var willOpen = open == null ? head.getAttribute('aria-expanded') !== 'true' : open;
    if (willOpen && !body.dataset.ready) { body.innerHTML = bodyHtml(S.byId[id]); body.dataset.ready = '1'; }
    head.setAttribute('aria-expanded', String(willOpen));
    body.hidden = !willOpen;
    S.listTouched = true;
  }
  function showInList(id) {
    toggleRow(id, true);
    var row = document.getElementById('row-' + id);
    if (!row) return;
    setHeadH();
    row.scrollIntoView({ behavior: 'smooth', block: 'start' });
    row.classList.remove('flash'); void row.offsetWidth; row.classList.add('flash');
  }
  function setHeadH() {
    var h = $('.places-head');
    if (h && h.offsetHeight) document.documentElement.style.setProperty('--head-h', h.offsetHeight + 'px');
  }

  /* ---------------- geolokalizacja ---------------- */
  function startGeo(force) {
    if (!('geolocation' in navigator)) return;
    if (S.geoWatch != null && !force) return;
    if (S.geoWatch != null) navigator.geolocation.clearWatch(S.geoWatch);
    S.geoWatch = navigator.geolocation.watchPosition(onPos, onGeoErr, { enableHighAccuracy: true, maximumAge: 15000, timeout: 30000 });
  }
  function stopGeo() {
    if (S.geoWatch != null && 'geolocation' in navigator) navigator.geolocation.clearWatch(S.geoWatch);
    S.geoWatch = null;
  }
  function onPos(pos) {
    var first = !S.me;
    S.me = { lat: pos.coords.latitude, lng: pos.coords.longitude, acc: pos.coords.accuracy };
    S.geoDenied = false;
    if (!S.map) return;
    var ll = [S.me.lat, S.me.lng];
    if (!S.meMarker) {
      S.meCircle = L.circle(ll, { radius: S.me.acc, color: '#1a73e8', weight: 1, opacity: 0.4, fillColor: '#1a73e8', fillOpacity: 0.1, interactive: false }).addTo(S.meLayer);
      S.meMarker = L.marker(ll, { icon: L.divIcon({ className: 'me-dot', html: '<span></span>', iconSize: [24, 24], iconAnchor: [12, 12] }), zIndexOffset: 2000, interactive: false, keyboard: false }).addTo(S.meLayer);
    } else {
      S.meMarker.setLatLng(ll);
      S.meCircle.setLatLng(ll).setRadius(Math.min(S.me.acc, 3000));
    }
    var lb = toolBtn('locate');
    if (lb) { lb.classList.add('geo-on'); lb.classList.remove('off'); }
    updateMeDist();
    if (S.pendingLocate) { S.pendingLocate = false; S.map.setView(ll, Math.max(S.map.getZoom(), 16)); }
    if (S.city && S.pref === 'me') {
      if (first) {
        updateDistTexts();
        if (!S.listTouched) resort(true);
      } else throttledDist();
    }
  }
  function throttledDist() {
    var now = Date.now();
    if (now - S.lastDistUpdate > 4000) { S.lastDistUpdate = now; updateDistTexts(); }
    else if (!S.distTimer) S.distTimer = setTimeout(function () { S.distTimer = null; S.lastDistUpdate = Date.now(); updateDistTexts(); }, 4000);
  }
  function onGeoErr(err) {
    if (err && err.code === 1) {
      S.geoDenied = true;
      stopGeo();
      var lb = toolBtn('locate');
      if (lb) lb.classList.add('off');
      if (S.pendingLocate || S.pref === 'me') toast('Brak zgody na lokalizację – odległości liczone od bazy.', 3500);
      S.pendingLocate = false;
    } else if (S.pendingLocate) {
      toast('Nie udało się ustalić lokalizacji – spróbuj za chwilę.');
      S.pendingLocate = false;
    }
  }

  /* ---------------- zdarzenia stałe ---------------- */
  function wireStatic() {
    $('.gate-logo').innerHTML = ico('pine-tree');
    $('#gateForm').addEventListener('submit', onGateSubmit);
    $('#chooseList').addEventListener('click', function (e) {
      var b = e.target.closest('[data-city]');
      if (b) openCity(b.dataset.city, 'push');
    });
    $('#backBtn').innerHTML = ico('chevron-left');
    $('#backBtn').addEventListener('click', function () {
      if (history.state && history.state.n26) history.back(); else showChoose();
    });
    $('#switchCity').addEventListener('click', function (e) {
      var b = e.target.closest('[data-city]');
      if (b) openCity(b.dataset.city, 'replace');
    });
    $('#legendBtn').innerHTML = ico('map-legend') + ' Legenda ' + ico('chevron-down', 'chev');
    $('#legendBtn').addEventListener('click', function () {
      var body = $('#legendBody'), open = body.hidden;
      body.hidden = !open;
      this.setAttribute('aria-expanded', String(open));
    });
    $('#toListBtn').innerHTML = 'Lista miejsc ' + ico('arrow-down');
    $('#toListBtn').addEventListener('click', function () { $('#places').scrollIntoView({ behavior: 'smooth', block: 'start' }); });
    $('#toMapBtn').innerHTML = ico('arrow-up') + ' Mapa';
    $('#toMapBtn').addEventListener('click', function () { window.scrollTo({ top: 0, behavior: 'smooth' }); });
    var seg = $$('.seg button');
    seg[0].innerHTML = ico('home') + ' bazy';
    seg[1].innerHTML = ico('crosshairs-gps') + ' mnie';
    seg.forEach(function (b) { b.addEventListener('click', function () { setPref(b.dataset.mode); }); });
    $('#resortBtn').innerHTML = ico('sort');
    $('#resortBtn').addEventListener('click', function () { resort(false); });
    $('#filterNote').addEventListener('click', function (e) {
      if (e.target.closest('[data-f="reset"]')) { resetFilters(); if (!$('#fpanel').hidden) renderPanel(); }
    });
    $('#plist').addEventListener('click', function (e) {
      var act = e.target.closest('[data-act]');
      if (act) {
        var id = act.closest('.prow').dataset.id;
        if (act.dataset.act === 'map') focusOnMap(id);
        else if (act.dataset.act === 'trail') showTrail(id);
        return;
      }
      var head = e.target.closest('.prow-head');
      if (head) toggleRow(head.closest('.prow').dataset.id);
    });
    $('#trailChip').addEventListener('click', function (e) { if (e.target.closest('button')) hideTrail(); });
    $('#forgetBtn').addEventListener('click', function () {
      try { localStorage.removeItem(LS_KEY); } catch (err) { /* ignore */ }
      location.reload();
    });
    window.addEventListener('popstate', function (e) {
      if (!S.data) return;
      var id = e.state && e.state.n26;
      if (id && S.data.cities[id]) openCity(id, 'none'); else showChoose();
    });
    wirePanel();
  }

  function boot() {
    loadPrefs();
    wireStatic();
    if (!window.TRIP_DATA_ENC) { fatal('Brak pliku z danymi (data.js).'); return; }
    if (!(window.crypto && crypto.subtle && window.TextEncoder)) {
      fatal('Ta przeglądarka nie potrafi odszyfrować danych. Otwórz stronę przez adres https:// w aktualnej przeglądarce (Chrome, Safari, Firefox, Edge).');
      return;
    }
    var stored = null;
    try { stored = localStorage.getItem(LS_KEY); } catch (e) { /* ignore */ }
    if (stored) {
      decrypt(b64dec(stored)).then(function (d) { S.data = d; afterUnlock(); })
        .catch(function () { try { localStorage.removeItem(LS_KEY); } catch (e) { /* ignore */ } showGate(); });
    } else showGate();
  }

  boot();
})();
