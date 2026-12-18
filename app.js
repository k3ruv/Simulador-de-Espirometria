/* Simulador de espirometria — interface (paciente, pulmão, gráficos, laudo e desafio). */
{
'use strict';
const E = window.Espiro;

// ---------- utilidades
const $ = (s, r = document) => r.querySelector(s);
const $$ = (s, r = document) => Array.from(r.querySelectorAll(s));
const NS = 'http://www.w3.org/2000/svg';
function mk(tag, attrs, pai) {
  const el = document.createElementNS(NS, tag);
  if (attrs) for (const k in attrs) el.setAttribute(k, attrs[k]);
  if (pai) pai.appendChild(el);
  return el;
}
function at(el, o) { for (const k in o) el.setAttribute(k, o[k]); }
const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
const nf = (x, d = 1) => E.fmt(Math.abs(x) < 0.5 * Math.pow(10, -d) ? 0 : x, d).replace('-', '−');
const sn = (x, d = 2) => (x < 0 ? '−' : '+') + E.fmt(Math.abs(x), d);
const fx = x => x.toFixed(1);
function lcg(s) { let a = s >>> 0; return () => (a = (Math.imul(a, 1664525) + 1013904223) >>> 0) / 4294967296; }
const reduz = matchMedia('(prefers-reduced-motion: reduce)');

// Catmull-Rom → Bézier
function curva(pts, fechada) {
  const n = pts.length;
  let d = 'M' + fx(pts[0][0]) + ',' + fx(pts[0][1]);
  const lim = fechada ? n : n - 1;
  for (let i = 0; i < lim; i++) {
    const p0 = pts[fechada ? (i - 1 + n) % n : Math.max(0, i - 1)];
    const p1 = pts[i], p2 = pts[(i + 1) % n];
    const p3 = pts[fechada ? (i + 2) % n : Math.min(n - 1, i + 2)];
    d += 'C' + fx(p1[0] + (p2[0] - p0[0]) / 6) + ',' + fx(p1[1] + (p2[1] - p0[1]) / 6) + ' ' +
      fx(p2[0] - (p3[0] - p1[0]) / 6) + ',' + fx(p2[1] - (p3[1] - p1[1]) / 6) + ' ' + fx(p2[0]) + ',' + fx(p2[1]);
  }
  return fechada ? d + 'Z' : d;
}
function noPoligono(poly, x, y) {
  let c = false;
  for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
    const [xi, yi] = poly[i], [xj, yj] = poly[j];
    if ((yi > y) !== (yj > y) && x < (xj - xi) * (y - yi) / (yj - yi) + xi) c = !c;
  }
  return c;
}
function aoLongo(pts, s) { // ponto a uma fração s (0..1) do comprimento de uma poligonal
  const L = [0];
  for (let k = 1; k < pts.length; k++) L.push(L[k - 1] + Math.hypot(pts[k][0] - pts[k - 1][0], pts[k][1] - pts[k - 1][1]));
  const alvo = clamp(s, 0, 1) * L[L.length - 1];
  for (let k = 1; k < pts.length; k++) {
    if (L[k] >= alvo) {
      const f = (alvo - L[k - 1]) / ((L[k] - L[k - 1]) || 1);
      return [pts[k - 1][0] + f * (pts[k][0] - pts[k - 1][0]), pts[k - 1][1] + f * (pts[k][1] - pts[k - 1][1])];
    }
  }
  return pts[pts.length - 1];
}

// ---------- estado
const SEV_PADRAO = { asma: 1, dpoc: 1, fibrose: 1, vas: 1 };
const VAR_PADRAO = { vas: 'fixa', erros: 'hesitacao' };
const st = {
  caso: 'normal', sev: 0, variante: null,
  sexo: 'F', idade: 24, alt: 165, peso: 60,
  vel: 1, eixo: 'exalado', aba: 'vt',
  base: 1 + Math.floor(Math.random() * 1e6), bd: false,
  placar: { ok: 0, n: 0 }, desafio: null, antes: null
};
let pac = null, pacBD = null, prev = null;
let idle = null, idlePac = null, idleDur = 6, tIdle = 0;
let simsPre = [], simsPos = [];
let atual = null; // { sim, fase, n, pac, novo }
let tAtual = 0, tocando = false, revisando = false, simVisivel = true;
let desloc = 0, deslocVia = 0, angTurb = 0;

const FASE_NOME = ['Respiração tranquila', 'Inspiração máxima', 'Pausa na CPT', 'Sopro explosivo', 'Expiração sustentada', 'Inspiração forçada', 'Fim da manobra'];
const FASE_PASSO = [0, 1, 1, 2, 3, 4, 5];
const SEGMENTO = ['pequenas vias aéreas', 'brônquio segmentar', 'brônquio lobar', 'brônquio principal', 'traqueia'];

const cfg = bd => ({ caso: st.caso, sev: st.sev, variante: st.variante, bd: !!bd, sexo: st.sexo, idade: st.idade, alt: st.alt, peso: st.peso });
function prepararSim(sim) {
  const n = sim.t.length, ini = new Array(7).fill(-1);
  for (let k = 0; k < n; k++) if (ini[sim.ph[k]] < 0) ini[sim.ph[k]] = k;
  sim.ini = ini;
  sim.dur = sim.t[n - 1];
  let ip = sim.iSopro;
  for (let k = sim.iSopro; k <= sim.iFim; k++) if (sim.F[k] > sim.F[ip]) ip = k;
  sim.iPFE = ip;
  sim.base = sim.iSopro - 1;
  sim.t0abs = sim.t[sim.base] + sim.m.t0;
  sim.i1s = indice(sim, sim.t0abs + 1);
  return sim;
}
const indice = (sim, t) => Math.min(sim.t.length - 1, Math.max(0, Math.round(t / E.DT)));
const semente = (fase, n) => (st.base * 7919 + (fase === 'pos' ? 104729 : 0) + n * 1299709) >>> 0;
function pacAtual() {
  if (!st.bd) return pac;
  if (!pacBD) pacBD = E.paciente(cfg(true));
  return pacBD;
}
function montarPaciente() {
  pac = E.paciente(cfg(false));
  pacBD = null;
  prev = E.curvaPrevista(pac.pred);
  montarIdle();
}
function montarIdle() {
  idlePac = pacAtual();
  idle = prepararSim(E.simular(idlePac, 4242));
  idleDur = idle.ini[1] > 0 ? idle.t[idle.ini[1] - 1] : 6;
  tIdle = 0;
}
const naDica = () => (st.desafio ? null : st.caso);

// ---------- textos
function narrar(ph, sim, p) {
  const c = naDica(), v = st.variante, s = st.sev;
  const pelTLC = Math.round(E.pel(p, p.TLC));
  let t;
  switch (ph) {
    case 0:
      t = 'Volume corrente em torno da CRF. A inspiração é ativa (diafragma); a expiração é passiva, movida pelo recolhimento elástico. A pressão pleural fica negativa o tempo todo, e as vias aéreas ficam abertas.';
      if (c === 'dpoc') t += s >= 2 ? ' Aqui a CRF está alta (hiperinsuflação) e a alça corrente quase encosta na curva máxima: há limitação ao fluxo já em repouso.' : ' Na DPOC a CRF sobe (hiperinsuflação) e sobra menos espaço para inspirar.';
      if (c === 'fibrose') t += ' O pulmão rígido puxa a CRF para baixo; a respiração fica mais curta e mais rápida.';
      if (c === 'asma') t += ' Fora da crise, a respiração tranquila pode parecer normal: o problema aparece no fluxo forçado.';
      return t;
    case 1: case 2:
      t = `Inspiração máxima até a capacidade pulmonar total (CPT): o diafragma desce, as costelas sobem em alça de balde e o recolhimento elástico chega ao máximo (cerca de ${pelTLC} cmH₂O no modelo). É ele que vai sustentar o fluxo e, pela tração dos septos alveolares, manter as vias aéreas abertas.`;
      if (c === 'fibrose') t += ' Na fibrose o pulmão é rígido: mesmo com esforço máximo a CPT é pequena, e o recolhimento, alto.';
      if (c === 'dpoc') t += ' No enfisema a CPT é grande, mas o recolhimento é baixo: as fibras elásticas foram destruídas.';
      if (c === 'erros' && v === 'incompleta') t += ' Erro: o paciente parou antes da CPT. A curva inteira sai menor, e a inspiração depois do sopro vai denunciar.';
      if (ph === 2) t += ' A pausa na CPT deve ser curta: pausas longas reduzem o pico e o VEF1.';
      return t;
    case 3:
      t = 'Contração explosiva dos músculos expiratórios: a pressão pleural sobe a cerca de +90 cmH₂O em centésimos de segundo. O pico de fluxo (PFE) acontece agora, logo no começo, e depende do esforço e do calibre das vias aéreas centrais.';
      if (c === 'erros' && v === 'hesitacao') t = 'Erro: início hesitante. O sopro começa fraco e só depois explode. A retroextrapolação joga o tempo zero para trás, e o volume retroextrapolado (VBE) passa do limite.';
      if (c === 'erros' && v === 'submaximo') t = 'Erro: esforço submáximo. A pressão pleural só chega a cerca de +40 cmH₂O: o pico sai baixo, arredondado e atrasado. Os critérios automáticos não pegam esse erro; o técnico precisa olhar a curva.';
      if (c === 'vas' && v !== 'extra') t += ' Aqui a estenose limita o fluxo máximo: em vez de pico, um platô.';
      return t;
    case 4:
      t = 'Fluxo limitado. Forma-se o ponto de igual pressão (PIP), onde a pressão dentro da via aérea iguala a pleural; dali até a boca a via aérea é comprimida, e soprar mais forte só comprime mais. Conforme o pulmão esvazia, o recolhimento cai e o PIP migra para vias aéreas menores.';
      if (c === 'dpoc') t = 'Recolhimento baixo e pequenas vias aéreas sem tração radial: o PIP já nasce na periferia e os bronquíolos colapsam (veja o zoom). O fluxo despenca logo depois do pico, a alça fica escavada e a expiração se arrasta. O ar que fica para trás é o aprisionamento aéreo.';
      if (c === 'asma') t += ' Na asma, a parede espessa, o músculo liso contraído e o muco estreitam a luz: a resistência sobe e o fluxo cai em todos os volumes (alça côncava).';
      if (c === 'fibrose') t = 'O recolhimento alto mantém as vias aéreas abertas: o PIP fica central e os fluxos ficam altos para o volume pulmonar. A expiração termina rápido, e o VEF1/CVF fica normal ou alto.';
      if (c === 'vas' && v === 'intra') t += ' A estenose intratorácica é comprimida pela pressão pleural positiva: platô expiratório.';
      if (c === 'vas' && v === 'fixa') t += ' Na estenose fixa o fluxo fica preso no platô até o pulmão esvaziar o bastante para cair abaixo dele.';
      if (c === 'erros' && v === 'precoce') t = 'Erro: o paciente parou de soprar antes do platô. A CVF fica subestimada e o VEF1/CVF, falsamente alto. O VEF1 ainda pode ser aproveitado.';
      if (c === 'erros' && v === 'tosse') t = 'Erro: tosse no primeiro segundo. As quedas bruscas de fluxo invalidam o VEF1 desta manobra.';
      if (sim && sim.m.tef >= 6 && c !== 'erros') t += ` Tempo expiratório desta manobra: ${nf(sim.m.tef, 1)} s.`;
      return t;
    case 5:
      t = 'Inspiração forçada: a pressão pleural fica bem negativa e puxa as vias aéreas intratorácicas para fora. Por isso, na asma e na DPOC, a alça inspiratória costuma ser quase normal.';
      if (c === 'vas' && v === 'extra') t = 'Na obstrução extratorácica variável, a pressão dentro da via aérea cai abaixo da atmosférica na inspiração e a lesão colaba: platô inspiratório. Na expiração ela se abre, e a alça expiratória fica normal.';
      if (c === 'vas' && v === 'fixa') t = 'Estenose fixa: o calibre não muda com a pressão, e a inspiração também fica presa num platô.';
      if (c === 'erros' && v === 'incompleta') t = 'Agora o paciente inspira até a CPT: a capacidade vital inspiratória maior que a CVF mostra que a inspiração antes do sopro foi incompleta.';
      return t;
    default:
      return 'Compare a alça com a curva prevista (tracejada) e veja abaixo se a manobra foi aceitável. O laudo usa os melhores valores das manobras aceitáveis.';
  }
}
function fala(ph, sim, i) {
  const v = st.caso === 'erros' ? st.variante : null;
  const tr = sim.t[i] - sim.t[sim.base];
  if (ph === 0) return ['Respire normal', 'pelo bocal.'];
  if (ph === 1) return ['Encha o peito,', 'tudo, tudo!'];
  if (ph === 2) return ['Isso… e agora…'];
  if (ph === 3) return v === 'hesitacao' ? ['Sopre de uma vez,', 'sem hesitar!'] : v === 'submaximo' ? ['Mais força!', 'Sopre tudo!'] : ['Sopre! Forte', 'e rápido!'];
  if (ph === 4) {
    if (v === 'precoce' && sim.F[i] < 0.05) return ['Não pare!', 'Continue!'];
    if (v === 'tosse' && sim.tosses && sim.tosses.some(tc => Math.abs(tr - tc) < 0.3)) return ['Tossiu… vamos', 'repetir depois.'];
    if (v === 'submaximo') return ['Mais força!', 'Sopre tudo!'];
    return tr > 5 ? ['Continue… mais,', 'mais, mais!'] : ['Continue,', 'não pare!'];
  }
  if (ph === 5) return ['Puxe o ar com', 'força, tudo!'];
  return ['Pode relaxar.'];
}

// ---------- paciente
const PAC = {};
function iniciarPaciente() {
  for (const id of ['tronco', 'cab', 'sup', 'rubor', 'sobr', 'olho', 'turb', 'part', 'braco-c', 'braco', 'ante-c', 'ante', 'mao', 'fala']) PAC[id] = $('#pac-' + id);
  PAC.parts = Array.from({ length: 7 }, () => mk('circle', { r: 2.2, cy: 86.5, cx: 220 }, PAC.part));
  PAC.pluma = Array.from({ length: 4 }, () => mk('circle', { r: 2, cy: 86.5, cx: 306 }, PAC.part));
  PAC.falaAtual = '';
}
function desenharPaciente(sim, i, p) {
  const V = sim.V[i], F = sim.F[i], ph = sim.ph[i], ppl = sim.ppl[i];
  const e = clamp((V - p.RV) / (p.TLC - p.RV), 0, 1.05);
  const eF = clamp((p.FRC - p.RV) / (p.TLC - p.RV), 0, 1);
  const forc = (ph === 3 || ph === 4) && ppl > 0 ? clamp(ppl / 70, 0, 1) : 0;
  const insp = ph === 5 || ph === 1 ? clamp(-F / 4, 0, 1) : 0;
  const ef = Math.max(forc, insp * 0.6);
  const lift = 7 * clamp((e - 0.8) / 0.2, 0, 1) + 3 * insp;
  const a = clamp((e - eF) * 2.4 - 1.2 * forc, -1, 1);
  const hx = 4 * forc, hy = 2.5 * forc - 0.6 * lift;
  const pts = [
    [126, 240], [115, 206], [112, 168], [118, 138 - lift * 0.5], [136, 118 - lift], [158, 106 - lift * 0.8],
    [176, 102 - lift * 0.6], [187, 108 - lift * 0.6], [195 + 4 * e, 122 - lift * 0.7], [203 + 13 * e, 146],
    [206 + 12 * e, 174], [202 + 6 * e + 5 * a, 196], [198 + 14 * a, 214], [191 + 8 * a, 232], [168, 247], [140, 247]
  ];
  PAC.tronco.setAttribute('d', curva(pts, true));
  PAC.sup.setAttribute('transform', `rotate(${(6.5 * forc).toFixed(2)} 140 238)`);
  PAC.cab.setAttribute('transform', `translate(${hx.toFixed(2)} ${hy.toFixed(2)})`);
  const sh = [150, 128 - lift], el = [193, 181 - lift * 0.4], ha = [257 + hx, 116 + hy];
  const dB = `M${fx(sh[0])},${fx(sh[1])}L${fx(el[0])},${fx(el[1])}`, dA = `M${fx(el[0])},${fx(el[1])}L${fx(ha[0])},${fx(ha[1])}`;
  PAC['braco-c'].setAttribute('d', dB); PAC.braco.setAttribute('d', dB);
  PAC['ante-c'].setAttribute('d', dA); PAC.ante.setAttribute('d', dA);
  at(PAC.mao, { cx: fx(ha[0]), cy: fx(ha[1]) });
  PAC.olho.setAttribute('ry', (2.6 - 1.9 * ef).toFixed(2));
  PAC.sobr.setAttribute('d', `M203,${fx(55 + 2 * ef)} L214,${fx(56 + 3.8 * ef)}`);
  // rubor com expiração prolongada
  let rub = 0;
  if (ph >= 3 && sim.iFim > 0) {
    const tE = Math.min(sim.t[i], sim.t[sim.iFim]) - sim.t[sim.base];
    rub = clamp((tE - 1.5) / 8, 0, 0.55);
    if (ph >= 5) rub *= clamp(1 - (sim.t[i] - sim.t[sim.iFim]) / 2.5, 0, 1);
  }
  PAC.rubor.setAttribute('opacity', rub.toFixed(2));
  PAC.turb.setAttribute('transform', `rotate(${angTurb.toFixed(1)} 271 86.5)`);
  const vis = clamp(Math.abs(F) / 0.6, 0, 1);
  PAC.parts.forEach((c, k) => {
    const s = (desloc + k / 7) % 1;
    at(c, { cx: fx(216 + s * 84), opacity: (vis * 0.9).toFixed(2) });
  });
  PAC.pluma.forEach((c, k) => {
    const s = (desloc * 1.3 + k / 4) % 1;
    at(c, { cx: fx(304 + s * 44), cy: fx(86.5 + (k % 2 ? 1 : -1) * s * 6), opacity: F > 0.05 ? (vis * (1 - s) * 0.8).toFixed(2) : 0 });
  });
  const linhas = fala(ph, sim, i), chave = linhas.join('|');
  if (chave !== PAC.falaAtual) {
    PAC.falaAtual = chave;
    PAC.fala.textContent = '';
    linhas.forEach((l, k) => { const t = mk('tspan', { x: 270, dy: k ? 19 : 0 }, PAC.fala); t.textContent = l; });
    PAC.fala.setAttribute('y', linhas.length > 1 ? 195 : 205);
  }
  $('#leit-pac').textContent = `fluxo ${nf(Math.abs(F), 1)} L/s${F > 0.05 ? ', saindo' : F < -0.05 ? ', entrando' : ''}`;
}

// ---------- pulmão
const LG = { mid: 280, top: 30, H0: 250, W0: 118, gD: 14, gE: 20 };
// o tórax é desenhado em coordenadas próprias e ampliado dentro do SVG
const TOR = { S: 1.12, tx: -97, ty: 2 };
const naTela = q => [TOR.tx + TOR.S * q[0], TOR.ty + TOR.S * q[1]];
const ZC = [112, 520], ZR = 74;
const PX = { x0: 50, x1: 418, y0: 650, y1: 728, pmin: -40, pmax: 130 };
const LUM0 = [9, 6.6, 4.8, 3.6, 2.7, 2.1], PAR0 = [2.3, 1.9, 1.5, 1.2, 1.0, 0.85];
const KAP = [0.62, 0.38, 0.24, 0.16, 0.08];
const xm = lado => (lado < 0 ? LG.mid - LG.gD : LG.mid + LG.gE);
const PUL = {};
let ARV = null, DEC = null;

function contorno(lado, W, H, dome) {
  const X = u => xm(lado) + lado * u * W, Y = v => LG.top + v * H, base = Y(1);
  const p = [
    [X(0.40), Y(0)], [X(0.70), Y(0.07)], [X(0.90), Y(0.30)], [X(1.0), Y(0.62)], [X(0.99), Y(0.98)],
    [X(0.80), base - dome * 0.62], [X(0.52), base - dome], [X(0.24), base - dome * 0.8], [X(0.04), base - dome * 0.55]
  ];
  if (lado < 0) p.push([X(-0.02), Y(0.62)], [X(0), Y(0.36)], [X(0.12), Y(0.10)]);
  else p.push([X(0.26), Y(0.74)], [X(0.18), Y(0.56)], [X(0), Y(0.38)], [X(0.12), Y(0.10)]);
  return p;
}
function geom(V, p) {
  const vis = V / p.tlcPrev;
  return {
    vis,
    H: LG.H0 * clamp(0.4 + 0.6 * vis, 0.42, 1.22),
    W: LG.W0 * clamp(0.86 + 0.14 * vis, 0.82, 1.05),
    dome: 44 * clamp(1.22 - 0.62 * vis, 0.32, 1)
  };
}
function gerarArvore() {
  const R = lcg(918273), segs = [], W = LG.W0, H = LG.H0;
  const poly = { '-1': contorno(-1, W, H, 30), '1': contorno(1, W, H, 30) };
  const dentro = (lado, b, m) => [[0, 0], [m, 0], [-m, 0], [0, m], [0, -m]].every(([dx, dy]) => noPoligono(poly[lado], b[0] + dx, b[1] + dy));
  const uv = (lado, q) => [(q[0] - xm(lado)) / (lado * W), (q[1] - LG.top) / H];
  const car = [LG.mid, LG.top + 0.26 * H];
  function ramo(lado, a, ang, len, g, cam) {
    let b = [a[0] + Math.cos(ang) * len, a[1] + Math.sin(ang) * len];
    if (g > 0 && !dentro(lado, b, 5)) {
      len *= 0.6;
      b = [a[0] + Math.cos(ang) * len, a[1] + Math.sin(ang) * len];
      if (!dentro(lado, b, 3)) return;
    }
    segs.push({ lado, g, cam, a: uv(lado, a), b: uv(lado, b), r: R() });
    if (g >= 5) return;
    let a1, a2;
    if (g === 0) { a1 = lado < 0 ? Math.PI + 0.42 : -0.42; a2 = lado < 0 ? Math.PI * 0.56 : Math.PI * 0.44; }
    else { const ab = 0.36 + 0.2 * R(), t = (R() - 0.5) * 0.2; a1 = ang - ab + t; a2 = ang + ab + t; }
    const l1 = len * (g === 0 ? 0.62 : 0.7 + 0.1 * R()), l2 = len * (g === 0 ? 0.92 : 0.7 + 0.1 * R());
    const desce1 = Math.sin(a1) > Math.sin(a2);
    ramo(lado, b, a1, l1, g + 1, cam && desce1);
    ramo(lado, b, a2, l2, g + 1, cam && !desce1);
  }
  ramo(-1, car, Math.PI * 0.66, 40, 0, true);
  ramo(1, car, Math.PI * 0.28, 48, 0, false);
  return { segs, cam: segs.filter(s => s.cam).sort((x, y) => x.g - y.g) };
}
function gerarDecor() {
  const R = lcg(5150), bolhas = [], favos = [];
  for (const lado of [-1, 1]) {
    for (let k = 0; k < 12; k++) bolhas.push({ lado, u: 0.22 + 0.6 * R(), v: 0.05 + 0.4 * R(), r: 7 + 9 * R() });
    for (let k = 0; k < 44; k++) {
      let u, v;
      if (R() < 0.55) { v = 0.5 + 0.46 * R(); u = 0.84 + 0.13 * R(); } else { u = 0.1 + 0.85 * R(); v = 0.9 + 0.08 * R(); }
      favos.push({ lado, u, v, r: 2.8 + 2.4 * R() });
    }
  }
  return { bolhas, favos };
}
const perfilCupula = u => (u >= 0.52 ? (1 - u) / 0.48 : 0.55 + 0.45 * (u - 0.04) / 0.48);

function iniciarPulmao() {
  ARV = gerarArvore();
  DEC = gerarDecor();
  const svg = $('#svg-pul');
  const defs = mk('defs', null, svg);
  const pat = mk('pattern', { id: 'ret', width: 7, height: 7, patternUnits: 'userSpaceOnUse', patternTransform: 'rotate(35)' }, defs);
  mk('path', { d: 'M0,0 L7,0 M0,0 L0,7', class: 'fissura', style: 'opacity:0.9' }, pat);
  PUL.clipD = mk('path', null, mk('clipPath', { id: 'clip-pd' }, defs));
  PUL.clipE = mk('path', null, mk('clipPath', { id: 'clip-pe' }, defs));
  mk('circle', { cx: ZC[0], cy: ZC[1], r: ZR }, mk('clipPath', { id: 'clip-zoom' }, defs));
  PUL.clipLuz = mk('ellipse', { cx: ZC[0], cy: ZC[1] }, mk('clipPath', { id: 'clip-luz' }, defs));

  const g = mk('g', { class: 'tor', transform: `translate(${TOR.tx} ${TOR.ty}) scale(${TOR.S})` }, svg);
  PUL.coluna = mk('rect', { class: 'coluna', x: LG.mid - 9, y: 0, width: 18, rx: 6 }, g);
  const gc = mk('g', null, g);
  PUL.costelas = Array.from({ length: 16 }, () => mk('path', { class: 'osso' }, gc));
  PUL.coracao = mk('ellipse', { class: 'coracao', rx: 54, ry: 42 }, g);
  PUL.pd = mk('path', { class: 'pulmao' }, g);
  PUL.pe = mk('path', { class: 'pulmao' }, g);
  PUL.retD = mk('path', { class: 'ret' }, g);
  PUL.retE = mk('path', { class: 'ret' }, g);
  const gbD = mk('g', { 'clip-path': 'url(#clip-pd)' }, g), gbE = mk('g', { 'clip-path': 'url(#clip-pe)' }, g);
  PUL.bolhas = DEC.bolhas.map(b => mk('circle', { class: 'bolha' }, b.lado < 0 ? gbD : gbE));
  PUL.favos = DEC.favos.map(b => mk('circle', { class: 'favo' }, b.lado < 0 ? gbD : gbE));
  PUL.fiss = [0, 1, 2].map(() => mk('path', { class: 'fissura' }, g));
  PUL.diaf = mk('path', { class: 'diafragma' }, g);
  PUL.zona = mk('path', { class: 'zona' }, g);
  PUL.traqP = mk('rect', { class: 'parede-f', rx: 4 }, g);
  PUL.traqL = mk('path', { class: 'luz-f' }, g);
  PUL.aneis = mk('path', { class: 'anel' }, g);
  PUL.entrada = mk('g', null, g);
  mk('line', { x1: LG.mid - 46, x2: LG.mid + 46, y1: LG.top + 4, y2: LG.top + 4, class: 'zero' }, PUL.entrada);
  const te = mk('text', { x: LG.mid + 50, y: LG.top + 8, class: 'rot' }, PUL.entrada); te.textContent = 'entrada torácica';
  PUL.tEst = mk('text', { class: 'rot' }, g); PUL.tEst.textContent = 'estenose';
  PUL.par = Array.from({ length: 6 }, () => mk('path', { class: 'parede' }, g));
  PUL.luz = Array.from({ length: 6 }, () => mk('path', { class: 'luz' }, g));
  PUL.muco = ARV.segs.filter(s => s.g >= 2).map(s => ({ s, el: mk('circle', { class: 'muco' }, g) }));
  PUL.parts = Array.from({ length: 14 }, () => mk('circle', { class: 'particula', r: 2.3 }, g));
  PUL.pipG = mk('g', null, g);
  PUL.pipHalo = mk('circle', { class: 'pip-halo', r: 11 }, PUL.pipG);
  PUL.pip = mk('circle', { class: 'pip', r: 5.5 }, PUL.pipG);
  PUL.pipTxt = mk('text', { class: 'rot-pip' }, PUL.pipG); PUL.pipTxt.textContent = 'PIP';
  PUL.lupa = mk('circle', { class: 'borda-zoom', r: 9, style: 'stroke-width:1.5' }, g);
  PUL.tTraq = mk('text', { class: 'rot', x: LG.mid + 16, y: 14 }, g); PUL.tTraq.textContent = 'traqueia';
  PUL.tDiaf = mk('text', { class: 'rot', 'text-anchor': 'middle' }, g); PUL.tDiaf.textContent = 'diafragma';
  PUL.lupaL = mk('path', { class: 'guia', 'stroke-dasharray': '3 3' }, svg);

  // zoom: bronquíolo e alvéolos
  const [zx, zy] = ZC, lx = zx + ZR + 22;
  const tz = mk('text', { class: 't-sec', x: 12, y: zy - ZR - 18 }, svg); tz.textContent = 'Zoom: bronquíolo e alvéolos';
  const gz = mk('g', { 'clip-path': 'url(#clip-zoom)' }, svg);
  PUL.zFundo = mk('rect', { x: zx - ZR, y: zy - ZR, width: 2 * ZR, height: 2 * ZR, class: 'alv-fundo' }, gz);
  PUL.zOut = Array.from({ length: 12 }, () => mk('circle', { class: 'alv' }, gz));
  PUL.zIn = Array.from({ length: 8 }, () => mk('circle', { class: 'alv' }, gz));
  PUL.zSep = Array.from({ length: 8 }, () => ({ l: mk('line', { class: 'septo' }, gz), a: mk('line', { class: 'septo roto' }, gz), b: mk('line', { class: 'septo roto' }, gz) }));
  PUL.zPar = mk('circle', { class: 'parede', cx: zx, cy: zy, fill: 'none' }, gz);
  PUL.zPar.style.fill = 'color-mix(in srgb, var(--parede) 30%, var(--alv-fundo))';
  PUL.zMus = mk('circle', { class: 'musc', cx: zx, cy: zy }, gz);
  PUL.zLuz = mk('ellipse', { class: 'luz-f', cx: zx, cy: zy }, gz);
  PUL.zMuco = mk('ellipse', { class: 'muco', 'clip-path': 'url(#clip-luz)' }, gz);
  mk('circle', { cx: zx, cy: zy, r: ZR, class: 'borda-zoom' }, svg);
  const rot = (x, y, txt, anc) => { const t = mk('text', { x, y, class: 'rot', 'text-anchor': anc || 'start' }, svg); t.textContent = txt; return t; };
  PUL.zLin = { alv: zy - 46, sep: zy - 14, mus: zy + 18, muco: zy + 50, x: lx };
  rot(lx, PUL.zLin.alv, 'alvéolos'); PUL.zGAlv = mk('path', { class: 'guia' }, svg);
  rot(lx, PUL.zLin.sep, 'septos de ligação'); PUL.zGSep = mk('path', { class: 'guia' }, svg);
  rot(lx, PUL.zLin.mus, 'músculo liso'); PUL.zGMus = mk('path', { class: 'guia' }, svg);
  PUL.zRotMuco = rot(lx, PUL.zLin.muco, 'muco'); PUL.zGMuco = mk('path', { class: 'guia' }, svg);

  // pressões ao longo da via aérea
  const tp = mk('text', { class: 't-sec', x: 12, y: PX.y0 - 26 }, svg); tp.textContent = 'Pressões na via aérea (cmH₂O)';
  mk('line', { class: 'eixo', x1: PX.x0, x2: PX.x0, y1: PX.y0 - 4, y2: PX.y1 + 4 }, svg);
  for (const P of [0, 50, 100]) {
    const y = pyP(P);
    mk('line', { class: 'eixo', x1: PX.x0 - 3, x2: PX.x0, y1: y, y2: y }, svg);
    rot(PX.x0 - 6, y + 4, String(P), 'end');
  }
  mk('line', { class: 'zero', x1: PX.x0, x2: PX.x1, y1: pyP(0), y2: pyP(0) }, svg);
  PUL.pComp = mk('polygon', { class: 'p-comp' }, svg);
  PUL.pVia = mk('line', { class: 'p-via' }, svg);
  PUL.pPpl = mk('line', { class: 'p-ppl' }, svg);
  PUL.pPel = mk('line', { class: 'p-pel' }, svg);
  PUL.pPelT = mk('text', { class: 't-pel' }, svg); PUL.pPelT.textContent = 'Pel';
  PUL.pViaT = mk('text', { class: 't-via' }, svg); PUL.pViaT.textContent = 'Palv';
  PUL.pPplT = mk('text', { class: 't-ppl', 'text-anchor': 'end' }, svg); PUL.pPplT.textContent = 'Ppl';
  PUL.pPip = mk('circle', { class: 'pip', r: 4.5 }, svg);
  PUL.pPipT = mk('text', { class: 't-pip', 'text-anchor': 'middle' }, svg); PUL.pPipT.textContent = 'PIP';
  rot(PX.x0, PX.y1 + 20, 'alvéolo'); rot(PX.x1, PX.y1 + 20, 'boca', 'end');
  PUL.pLeit = rot(12, PX.y1 + 44, '');
  PUL.pLoc = mk('text', { class: 'rot-pip', x: 12, y: PX.y1 + 66 }, svg);
}
function pyP(P) { return PX.y1 - (clamp(P, PX.pmin, PX.pmax) - PX.pmin) / (PX.pmax - PX.pmin) * (PX.y1 - PX.y0); }

function desenharPulmao(sim, i, p) {
  const V = sim.V[i], F = sim.F[i], ppl = sim.ppl[i], ph = sim.ph[i];
  const f = p.fis, G = geom(V, p);
  const e = clamp((V - p.RV) / (p.TLC - p.RV), 0, 1.05);
  const enf = f.alv === 'enfisema', fib = f.alv === 'fibrose' ? (f.fib || 0.5) : 0;
  const base = LG.top + G.H;
  // pressões e ponto de igual pressão
  const pel = E.pel(p, V), palv = ppl + pel;
  const temPIP = ppl > 0.5 && F > 0.02 && (ph === 3 || ph === 4);
  const phi = temPIP ? clamp(pel / palv, 0.002, 0.998) : null;
  const res = f.res, cum = [0];
  for (const r of res) cum.push(cum[cum.length - 1] + r);
  const comp = res.map((r, k) => {
    const tm = palv * (1 - (cum[k] + r / 2)) - ppl;
    if (tm >= 0) return 1 + 0.05 * clamp(tm / 30, 0, 1);
    const fc = k === 0 ? f.colapso : 1 + (f.colapso - 1) * 0.3;
    return clamp(1 - KAP[k] * fc * clamp(-tm / 25, 0, 1), 0.12, 1);
  });

  // contornos
  const cd = contorno(-1, G.W, G.H, G.dome), ce = contorno(1, G.W, G.H, G.dome);
  const dD = curva(cd, true), dE = curva(ce, true);
  PUL.pd.setAttribute('d', dD); PUL.pe.setAttribute('d', dE);
  PUL.clipD.setAttribute('d', dD); PUL.clipE.setAttribute('d', dE);
  const dens = clamp(0.32 + 0.38 * (1 - e) + 0.2 * fib - (enf ? 0.12 : 0), 0.15, 0.95).toFixed(2);
  PUL.pd.style.fillOpacity = dens; PUL.pe.style.fillOpacity = dens;
  for (const [el, d] of [[PUL.retD, dD], [PUL.retE, dE]]) { el.setAttribute('d', d); el.style.opacity = fib ? (0.25 + 0.45 * fib).toFixed(2) : 0; }
  const X = (lado, u) => xm(lado) + lado * u * G.W, Y = v => LG.top + v * G.H;
  // fissuras
  PUL.fiss[0].setAttribute('d', `M${fx(X(-1, 0.98))},${fx(Y(0.47))} Q${fx(X(-1, 0.6))},${fx(Y(0.5))} ${fx(X(-1, 0.22))},${fx(Y(0.47))}`);
  PUL.fiss[1].setAttribute('d', `M${fx(X(-1, 0.94))},${fx(Y(0.36))} Q${fx(X(-1, 0.6))},${fx(Y(0.62))} ${fx(X(-1, 0.34))},${fx(base - G.dome * 0.95)}`);
  PUL.fiss[2].setAttribute('d', `M${fx(X(1, 0.94))},${fx(Y(0.32))} Q${fx(X(1, 0.62))},${fx(Y(0.6))} ${fx(X(1, 0.34))},${fx(base - G.dome * 0.85)}`);
  // diafragma
  const bd = lado => [[X(lado, 0.99), Y(0.98)], [X(lado, 0.8), base - G.dome * 0.62], [X(lado, 0.52), base - G.dome], [X(lado, 0.24), base - G.dome * 0.8], [X(lado, 0.04), base - G.dome * 0.55]];
  const pd = [...bd(-1), [LG.mid, base - G.dome * 0.42 + 4], ...bd(1).reverse()];
  PUL.diaf.setAttribute('d', curva(pd, false));
  at(PUL.tDiaf, { x: fx(X(1, 0.56)), y: fx(base + 15) });
  // coração apoiado no diafragma
  at(PUL.coracao, { cx: LG.mid + 26, cy: fx(base - G.dome * 0.5 - 38), transform: `rotate(-18 ${LG.mid + 26} ${fx(base - G.dome * 0.5 - 38)})` });
  // costelas (alça de balde) e coluna
  at(PUL.coluna, { height: fx(base + 14) });
  const wf = v => E.interp([0, 0.07, 0.3, 0.62, 1], [0.4, 0.7, 0.9, 1.0, 0.99], v);
  for (let k = 0; k < 8; k++) {
    const v = 0.05 + k * 0.118, y = LG.top + v * G.H, droop = 10 + 18 * (1 - e);
    [-1, 1].forEach((lado, j) => {
      const xl = xm(lado) + lado * (wf(v) * G.W + 16);
      PUL.costelas[k * 2 + j].setAttribute('d', `M${LG.mid + lado * 8},${fx(y - 6)} Q${fx((LG.mid + xl) / 2 + lado * 10)},${fx(y - 14 + 8 * (1 - e))} ${fx(xl)},${fx(y + droop)}`);
    });
  }
  // enfisema e fibrose
  const nB = enf ? Math.round(12 * clamp((f.quebra - 0.2) / 0.6, 0, 1)) : 0;
  DEC.bolhas.forEach((b, k) => {
    const on = (k % 12) < nB;
    at(PUL.bolhas[k], { cx: fx(X(b.lado, b.u)), cy: fx(Y(b.v)), r: fx(b.r * G.W / LG.W0), visibility: on ? 'visible' : 'hidden' });
  });
  const nF = fib ? Math.round(44 * fib) : 0;
  DEC.favos.forEach((b, k) => {
    const on = (k % 44) < nF;
    const y = b.v > 0.8 ? Y(b.v) - G.dome * perfilCupula(b.u) : Y(b.v);
    at(PUL.favos[k], { cx: fx(X(b.lado, b.u)), cy: fx(y), r: b.r, visibility: on ? 'visible' : 'hidden' });
  });

  // traqueia (e estenose)
  const yc = LG.top + 0.26 * G.H, hw = 7.5 * comp[4], wall = 3.6;
  at(PUL.traqP, { x: LG.mid - hw - wall, y: -6, width: 2 * (hw + wall), height: fx(yc + 6) });
  let ys = null, hs = hw;
  const vas = st.caso === 'vas' && p.cap;
  if (vas) {
    const vv = st.variante || 'fixa';
    ys = vv === 'extra' ? 14 : vv === 'intra' ? yc - 20 : yc * 0.5;
    const c = vv === 'extra' ? p.cap.i / 0.75 : p.cap.e;
    let w = 0.22 + 0.6 * clamp(c / p.pred.pfe.P, 0, 1);
    if (vv === 'extra') w *= F < -0.05 ? 0.6 : 1.1;
    if (vv === 'intra') w *= ppl > 5 ? 0.6 : 1.1;
    hs = hw * clamp(w, 0.15, 1);
    at(PUL.tEst, { x: LG.mid + hw + wall + 6, y: fx(ys + 4), visibility: 'visible' });
  } else PUL.tEst.setAttribute('visibility', 'hidden');
  PUL.entrada.setAttribute('visibility', vas && st.variante !== 'fixa' ? 'visible' : 'hidden');
  const L = LG.mid - hw, Rr = LG.mid + hw;
  let dT;
  if (ys === null) dT = `M${fx(L)},-6 L${fx(L)},${fx(yc)} L${fx(Rr)},${fx(yc)} L${fx(Rr)},-6 Z`;
  else {
    const sL = LG.mid - hs, sR = LG.mid + hs;
    dT = `M${fx(L)},-6 L${fx(L)},${fx(ys - 12)} C${fx(L)},${fx(ys - 4)} ${fx(sL)},${fx(ys - 6)} ${fx(sL)},${fx(ys)} C${fx(sL)},${fx(ys + 6)} ${fx(L)},${fx(ys + 4)} ${fx(L)},${fx(ys + 12)} L${fx(L)},${fx(yc)} ` +
      `L${fx(Rr)},${fx(yc)} L${fx(Rr)},${fx(ys + 12)} C${fx(Rr)},${fx(ys + 4)} ${fx(sR)},${fx(ys + 6)} ${fx(sR)},${fx(ys)} C${fx(sR)},${fx(ys - 6)} ${fx(Rr)},${fx(ys - 4)} ${fx(Rr)},${fx(ys - 12)} L${fx(Rr)},-6 Z`;
  }
  PUL.traqL.setAttribute('d', dT);
  let dA = '';
  for (let y = 4; y < yc - 6; y += 11) if (ys === null || Math.abs(y - ys) > 13) dA += `M${fx(L - wall + 1)},${fx(y)} L${fx(Rr + wall - 1)},${fx(y)}`;
  PUL.aneis.setAttribute('d', dA);

  // árvore brônquica
  const car = [LG.mid, yc];
  const P = (lado, q) => [xm(lado) + lado * q[0] * G.W, LG.top + q[1] * G.H];
  const ds = ['', '', '', '', '', ''];
  const lumF = g => (g >= 2 ? f.lum : 1 - (1 - f.lum) * 0.4) * (0.85 + 0.2 * e);
  const parF = g => (g >= 1 ? f.parede : 1 + (f.parede - 1) * 0.5);
  const kG = g => (g >= 3 ? 0 : 3 - g);
  for (const s of ARV.segs) {
    const a = s.g === 0 ? car : P(s.lado, s.a), b = P(s.lado, s.b);
    s.pa = a; s.pb = b;
    ds[s.g] += `M${fx(a[0])},${fx(a[1])}L${fx(b[0])},${fx(b[1])}`;
  }
  for (let g = 0; g < 6; g++) {
    const lum = LUM0[g] * lumF(g) * comp[kG(g)];
    PUL.par[g].setAttribute('d', ds[g]); PUL.luz[g].setAttribute('d', ds[g]);
    PUL.par[g].style.strokeWidth = (lum + 2 * PAR0[g] * parF(g)).toFixed(2);
    PUL.luz[g].style.strokeWidth = lum.toFixed(2);
  }
  const muco = f.muco || 0;
  for (const m of PUL.muco) {
    const s = m.s, on = s.r < muco * 0.3;
    if (!on) { m.el.setAttribute('visibility', 'hidden'); continue; }
    const lum = LUM0[s.g] * lumF(s.g) * comp[kG(s.g)];
    at(m.el, { visibility: 'visible', cx: fx((s.pa[0] + s.pb[0]) / 2), cy: fx((s.pa[1] + s.pb[1]) / 2), r: Math.max(1.1, lum * 0.55).toFixed(2) });
  }

  // caminho do PIP: pequenas vias aéreas (direita, lobo inferior) → traqueia
  const ends = [];
  for (const s of ARV.cam) ends[s.g] = s.pb;
  const k0 = [];
  for (let g = 5; g >= 2; g--) if (ends[g]) k0.push(ends[g]);
  const trechos = [k0.length > 1 ? k0 : [ends[2], ends[2]], [ends[2], ends[1]], [ends[1], ends[0]], [ends[0], car], [car, [LG.mid, -6]]];
  const caminho = [...k0, ends[1], ends[0], car, [LG.mid, -6]];
  // lupa no fim do caminho e ligação com o zoom
  const p0 = k0[0];
  at(PUL.lupa, { cx: fx(p0[0]), cy: fx(p0[1]) });
  const q0 = naTela([p0[0] - 6, p0[1] + 7]);
  PUL.lupaL.setAttribute('d', `M${fx(q0[0])},${fx(q0[1])} L${ZC[0] + 24},${ZC[1] - ZR + 4}`);
  if (temPIP) {
    let k = 0;
    while (k < 4 && phi > cum[k + 1]) k++;
    const fr = (phi - cum[k]) / res[k];
    const q = aoLongo(trechos[k], fr);
    PUL.pipG.setAttribute('visibility', 'visible');
    at(PUL.pipHalo, { cx: fx(q[0]), cy: fx(q[1]) });
    at(PUL.pip, { cx: fx(q[0]), cy: fx(q[1]) });
    at(PUL.pipTxt, { x: fx(q[0] + 10), y: fx(q[1] - 8) });
    const jus = [q];
    for (let j = k; j < 5; j++) jus.push(trechos[j][trechos[j].length - 1]);
    PUL.zona.setAttribute('d', 'M' + jus.map(z => fx(z[0]) + ',' + fx(z[1])).join(' L'));
    PUL.zona.setAttribute('visibility', 'visible');
    PUL.pLoc.textContent = 'PIP: ' + SEGMENTO[k] + (k === 0 ? ' (sem cartilagem)' : '');
  } else {
    PUL.pipG.setAttribute('visibility', 'hidden');
    PUL.zona.setAttribute('visibility', 'hidden');
    PUL.pLoc.textContent = ppl <= 0.5 ? 'Sem PIP: Ppl negativa, vias aéreas abertas' : 'Sem fluxo, sem PIP';
  }
  // partículas de ar no caminho
  const vp = clamp(Math.abs(F) / 1.2, 0, 1);
  PUL.parts.forEach((c, k) => {
    const s = (deslocVia + k / PUL.parts.length) % 1, q = aoLongo(caminho, s);
    at(c, { cx: fx(q[0]), cy: fx(q[1]), opacity: (vp * 0.85).toFixed(2) });
  });

  desenharZoom(e, comp[0], p, fib, enf);

  // gráfico de pressões
  const xP = PX.x0, x1 = PX.x1;
  at(PUL.pVia, { x1: xP, y1: fx(pyP(palv)), x2: x1, y2: fx(pyP(0)) });
  at(PUL.pPpl, { x1: xP, y1: fx(pyP(ppl)), x2: x1, y2: fx(pyP(ppl)) });
  at(PUL.pPel, { x1: xP + 6, y1: fx(pyP(ppl)), x2: xP + 6, y2: fx(pyP(palv)) });
  const gap = Math.abs(pyP(ppl) - pyP(palv));
  at(PUL.pPelT, { x: xP + 11, y: fx((pyP(ppl) + pyP(palv)) / 2 + 4), visibility: gap > 15 ? 'visible' : 'hidden' });
  at(PUL.pViaT, { x: xP + 11, y: fx(pyP(palv) - (palv >= ppl ? 6 : -14)) });
  at(PUL.pPplT, { x: x1 - 2, y: fx(pyP(ppl) + (ppl > palv * 0.5 ? -6 : 14)) });
  if (temPIP) {
    const xq = xP + phi * (x1 - xP);
    at(PUL.pPip, { cx: fx(xq), cy: fx(pyP(ppl)), visibility: 'visible' });
    at(PUL.pPipT, { x: fx(clamp(xq, PX.x0 + 14, PX.x1 - 14)), y: fx(pyP(ppl) + 19), visibility: 'visible' });
    PUL.pComp.setAttribute('points', `${fx(xq)},${fx(pyP(ppl))} ${x1},${fx(pyP(ppl))} ${x1},${fx(pyP(0))}`);
    PUL.pComp.setAttribute('visibility', 'visible');
  } else {
    PUL.pPip.setAttribute('visibility', 'hidden');
    PUL.pPipT.setAttribute('visibility', 'hidden');
    PUL.pComp.setAttribute('visibility', 'hidden');
  }
  PUL.pLeit.textContent = `Ppl ${sn(ppl, 0)} · Pel ${nf(pel, 0)} · Palv ${sn(palv, 0)} cmH₂O`;
  $('#leit-pul').textContent = `volume ${nf(V, 1)} L · CPT ${nf(p.TLC, 1)} L`;
}

function desenharZoom(e, comp0, p, fib, enf) {
  const f = p.fis, [cx, cy] = ZC;
  PUL.zFundo.style.fill = fib ? 'var(--colageno)' : '';
  const nIn = enf ? 5 : 8, dIn = enf ? 47 : 42;
  const raIn = (enf ? 24 : fib ? 12.5 : 16.5) * (0.7 + 0.4 * e);
  const nOut = enf ? 7 : 12, dOut = enf ? 86 : 72;
  const raOut = (enf ? 27 : fib ? 12.5 : 16.5) * (0.7 + 0.4 * e);
  const sw = fib ? (1.4 + 3.4 * fib).toFixed(2) : enf ? '1.1' : '1.4';
  const dash = enf ? '7 5' : 'none';
  PUL.zIn.forEach((c, k) => {
    if (k >= nIn) { c.setAttribute('visibility', 'hidden'); return; }
    const th = 2 * Math.PI * k / nIn;
    at(c, { visibility: 'visible', cx: fx(cx + dIn * Math.cos(th)), cy: fx(cy + dIn * Math.sin(th)), r: fx(raIn), 'stroke-width': sw, 'stroke-dasharray': dash });
  });
  PUL.zOut.forEach((c, k) => {
    if (k >= nOut) { c.setAttribute('visibility', 'hidden'); return; }
    const th = 2 * Math.PI * (k + 0.5) / nOut;
    at(c, { visibility: 'visible', cx: fx(cx + dOut * Math.cos(th)), cy: fx(cy + dOut * Math.sin(th)), r: fx(raOut), 'stroke-width': sw, 'stroke-dasharray': dash });
  });
  const rl = 9.5 * f.lum * (0.8 + 0.3 * e), wall = 3.4 * (f.parede || 1), rOut = rl + wall;
  at(PUL.zPar, { r: fx(rl + wall / 2), 'stroke-width': fx(wall) });
  const rm = rl + wall * 0.62;
  at(PUL.zMus, { r: fx(rm), 'stroke-width': (1.3 * Math.pow(f.parede || 1, 1.3)).toFixed(2) });
  const rx = rl * (1 + 0.35 * (1 - comp0)), ry = rl * Math.min(1, comp0);
  at(PUL.zLuz, { rx: fx(rx), ry: fx(Math.max(0.6, ry)) });
  at(PUL.clipLuz, { rx: fx(rx), ry: fx(Math.max(0.6, ry)) });
  const muco = f.muco || 0;
  if (muco > 0) {
    const mr = rl * 0.62 * Math.sqrt(muco);
    at(PUL.zMuco, { visibility: 'visible', cx: fx(cx + rl * 0.25), cy: fx(cy + rl * 0.15), rx: fx(mr), ry: fx(mr * 0.72) });
  } else PUL.zMuco.setAttribute('visibility', 'hidden');
  const nRoto = Math.round(8 * (f.quebra || 0)), ordem = [0, 4, 2, 6, 1, 5, 3, 7];
  const r2 = enf ? 30 : dIn * Math.cos(Math.PI / 8) + 2, swS = fib ? 2.6 : 1.7;
  PUL.zSep.forEach((sp, k) => {
    const th = 2 * Math.PI * k / 8 + Math.PI / 8, c = Math.cos(th), s = Math.sin(th);
    const roto = ordem.indexOf(k) < nRoto;
    const pt = r => [fx(cx + r * c), fx(cy + r * s)];
    if (!roto) {
      const [a1, b1] = pt(rOut), [a2, b2] = pt(r2);
      at(sp.l, { x1: a1, y1: b1, x2: a2, y2: b2, visibility: 'visible', 'stroke-width': swS });
      sp.a.setAttribute('visibility', 'hidden'); sp.b.setAttribute('visibility', 'hidden');
    } else {
      sp.l.setAttribute('visibility', 'hidden');
      const [a1, b1] = pt(rOut), [a2, b2] = pt(rOut + 5), [a3, b3] = pt(r2 - 6), [a4, b4] = pt(r2);
      at(sp.a, { x1: a1, y1: b1, x2: a2, y2: b2, visibility: 'visible', 'stroke-width': swS });
      at(sp.b, { x1: a3, y1: b3, x2: a4, y2: b4, visibility: 'visible', 'stroke-width': swS });
    }
  });
  const Z = PUL.zLin, x0 = Z.x - 4, ponto = (r, grau) => [fx(cx + r * Math.cos(grau * Math.PI / 180)), fx(cy + r * Math.sin(grau * Math.PI / 180))];
  const ligar = (el, y, q) => el.setAttribute('d', `M${x0},${y - 4} L${q[0]},${q[1]}`);
  ligar(PUL.zGAlv, Z.alv, ponto(enf ? dIn : dIn + 4, -52));
  const thS = 2 * Math.PI * 7 / 8 + Math.PI / 8, rS = (rOut + r2) / 2;
  ligar(PUL.zGSep, Z.sep, [fx(cx + rS * Math.cos(thS)), fx(cy + rS * Math.sin(thS))]);
  ligar(PUL.zGMus, Z.mus, ponto(rm, 28));
  const mv = muco > 0 ? 'visible' : 'hidden';
  PUL.zRotMuco.setAttribute('visibility', mv); PUL.zGMuco.setAttribute('visibility', mv);
  ligar(PUL.zGMuco, Z.muco, [fx(cx + rl * 0.45), fx(cy + rl * 0.45)]);
}

// ---------- gráficos (canvas)
const COR = {};
function lerCores() {
  const s = document.createElement('span');
  s.style.display = 'none';
  document.body.appendChild(s);
  for (const k of ['texto', 'suave', 'linha', 'grade', 'pre', 'pos', 'acento', 'prev', 'painel']) {
    s.style.color = `var(--${k})`;
    COR[k] = getComputedStyle(s).color;
  }
  s.remove();
}
function alfa(c, a) {
  let m = c.match(/rgba?\(([^)]+)\)/);
  if (m) { const p = m[1].split(/[\s,/]+/).filter(Boolean).map(Number); return `rgba(${p[0]},${p[1]},${p[2]},${a})`; }
  m = c.match(/color\(srgb ([^)]+)\)/);
  if (m) { const p = m[1].split(/[\s/]+/).filter(Boolean).map(Number); return `rgba(${Math.round(p[0] * 255)},${Math.round(p[1] * 255)},${Math.round(p[2] * 255)},${a})`; }
  return c;
}
const GR = {};
function criarGrafico(id) {
  const cv = $('#' + id);
  return { cv, ctx: cv.getContext('2d'), est: document.createElement('canvas'), w: 0, h: 0, dpr: 1, sujo: true };
}
function medir(g) {
  const r = g.cv.getBoundingClientRect(), dpr = Math.min(2, window.devicePixelRatio || 1);
  const w = Math.max(20, Math.round(r.width)), h = Math.max(20, Math.round(r.height));
  if (w !== g.w || h !== g.h || dpr !== g.dpr) {
    g.w = w; g.h = h; g.dpr = dpr;
    g.cv.width = w * dpr; g.cv.height = h * dpr;
    g.est.width = w * dpr; g.est.height = h * dpr;
    g.sujo = true;
  }
}
function sujar() { for (const k in GR) GR[k].sujo = true; }
function passoBonito(faixa, alvo) {
  const bruto = faixa / alvo, mag = Math.pow(10, Math.floor(Math.log10(bruto))), n = bruto / mag;
  return (n < 1.5 ? 1 : n < 3 ? 2 : n < 7 ? 5 : 10) * mag;
}
const FONTE = '11.5px "Libre Franklin", system-ui, sans-serif';
const todasSims = () => [...simsPre, ...simsPos, ...(atual && atual.novo ? [atual.sim] : [])];

function dominioFV() {
  const ps = [pac, pacBD].filter(Boolean), sims = todasSims();
  const xMax = Math.max(pac.pred.cvf.P, prev.m.cvf, ...ps.map(p => p.env.VCe), ...sims.map(s => s.TLC - Math.min(s.V[s.iFim], s.V[s.ini[0]]))) * 1.05 + 0.25;
  const vTop = Math.max(pac.tlcPrev, ...ps.map(p => p.TLC)) * 1.03 + 0.2;
  const vBot = Math.max(0, Math.min(pac.tlcPrev - pac.pred.cvf.P, ...ps.map(p => p.RV)) - 0.5);
  const yMax = Math.max(pac.pred.pfe.P, ...sims.map(s => s.m.pfe)) * 1.12;
  const yMin = Math.max(prev.pif, 2, ...sims.map(s => s.ins.pif)) * 1.18;
  return { xMax, vTop, vBot, yMax, yMin };
}
function eixos(c, g, M, xs, xLab, ys, yLab) {
  c.font = FONTE; c.lineWidth = 1;
  c.strokeStyle = COR.grade; c.fillStyle = COR.suave;
  c.textAlign = 'center'; c.textBaseline = 'top';
  for (const [v, txt] of xs) { const x = g.X(v); c.beginPath(); c.moveTo(x, M.t); c.lineTo(x, g.h - M.b); c.stroke(); c.fillText(txt, x, g.h - M.b + 5); }
  c.textAlign = 'right'; c.textBaseline = 'middle';
  for (const [v, txt] of ys) { const y = g.Y(v); c.beginPath(); c.moveTo(M.l, y); c.lineTo(g.w - M.r, y); c.stroke(); c.fillText(txt, M.l - 6, y); }
  c.textAlign = 'left'; c.textBaseline = 'top'; c.fillText(yLab, M.l + 5, M.t + 3);
  c.textAlign = 'right'; c.textBaseline = 'bottom'; c.fillText(xLab, g.w - M.r - 3, g.h - M.b - 4);
}
const qFV = (s, V) => (st.eixo === 'absoluto' ? V : s.TLC - V);
function tracoFV(c, g, s, i0, i1, passo) {
  c.beginPath();
  c.moveTo(g.X(qFV(s, s.V[i0])), g.Y(s.F[i0]));
  for (let i = i0 + passo; i < i1; i += passo) c.lineTo(g.X(qFV(s, s.V[i])), g.Y(s.F[i]));
  c.lineTo(g.X(qFV(s, s.V[i1])), g.Y(s.F[i1]));
  c.stroke();
}
function estaticoFV() {
  const g = GR.fv, c = g.est.getContext('2d');
  c.setTransform(g.dpr, 0, 0, g.dpr, 0, 0);
  c.clearRect(0, 0, g.w, g.h);
  const D = dominioFV(), M = { l: 40, r: 10, t: 8, b: 26 };
  const abs = st.eixo === 'absoluto', w = g.w - M.l - M.r, h = g.h - M.t - M.b;
  g.X = q => M.l + (abs ? (D.vTop - q) / (D.vTop - D.vBot) : q / D.xMax) * w;
  g.Y = f => M.t + (D.yMax - f) / (D.yMax + D.yMin) * h;
  const xs = [], sx = passoBonito(abs ? D.vTop - D.vBot : D.xMax, Math.max(3, w / 70));
  if (abs) for (let v = Math.ceil(D.vBot / sx) * sx; v <= D.vTop; v += sx) xs.push([v, nf(v, sx < 1 ? 1 : 0)]);
  else for (let v = 0; v <= D.xMax; v += sx) xs.push([v, nf(v, sx < 1 ? 1 : 0)]);
  const ys = [], sy = passoBonito(D.yMax + D.yMin, Math.max(3, h / 36));
  for (let f = -Math.floor(D.yMin / sy) * sy; f <= D.yMax; f += sy) ys.push([f, nf(f, 0)]);
  eixos(c, g, M, xs, abs ? 'volume pulmonar (L)' : 'volume (L)', ys, 'fluxo (L/s)');
  c.strokeStyle = alfa(COR.suave, 0.7); c.lineWidth = 1;
  c.beginPath(); c.moveTo(M.l, g.Y(0)); c.lineTo(g.w - M.r, g.Y(0)); c.stroke();
  c.fillStyle = COR.suave; c.textAlign = 'right'; c.textBaseline = 'bottom';
  c.fillText('expiração', g.w - M.r - 3, g.Y(0) - 3);
  c.textBaseline = 'top'; c.fillText('inspiração', g.w - M.r - 3, g.Y(0) + 3);
  // curva prevista
  const tp = abs ? pac.tlcPrev : 0, qp = u => (abs ? tp - u : u);
  c.setLineDash([5, 4]); c.strokeStyle = COR.prev; c.lineWidth = 1.6;
  c.beginPath();
  prev.U.forEach((u, k) => (k ? c.lineTo(g.X(qp(u)), g.Y(prev.F[k])) : c.moveTo(g.X(qp(u)), g.Y(prev.F[k]))));
  const cvfP = prev.m.cvf;
  for (let k = 0; k <= 60; k++) {
    const x = cvfP * (1 - k / 60), yy = 0.06 + 0.94 * k / 60;
    c.lineTo(g.X(qp(x)), g.Y(-prev.pif * Math.sqrt(Math.max(0, 1 - (2 * yy - 1) * (2 * yy - 1)))));
  }
  c.stroke(); c.setLineDash([]);
  // manobras anteriores
  for (const [lista, cor] of [[simsPre, COR.pre], [simsPos, COR.pos]]) {
    for (const s of lista) {
      if (atual && s === atual.sim) continue;
      c.strokeStyle = alfa(cor, 0.3); c.lineWidth = 1.3;
      tracoFV(c, g, s, s.base, s.ini[6] > 0 ? s.ini[6] : s.iInsFim, 6);
    }
  }
  g.sujo = false;
}
function quadroFV(sim, i) {
  const g = GR.fv;
  medir(g);
  if (g.sujo) estaticoFV();
  const c = g.ctx;
  c.setTransform(1, 0, 0, 1, 0, 0);
  c.clearRect(0, 0, g.cv.width, g.cv.height);
  c.drawImage(g.est, 0, 0);
  if (!sim) return;
  c.setTransform(g.dpr, 0, 0, g.dpr, 0, 0);
  const cor = atual.fase === 'pos' ? COR.pos : COR.pre;
  c.lineJoin = 'round';
  const i1 = sim.ini[1];
  c.strokeStyle = alfa(cor, 0.75); c.lineWidth = 1.4;
  tracoFV(c, g, sim, 0, Math.min(i, i1 > 0 ? i1 : i), 3);
  if (i > i1 && i1 > 0) { c.strokeStyle = cor; c.lineWidth = 2.6; tracoFV(c, g, sim, i1, i, 2); }
  c.font = FONTE; c.fillStyle = COR.texto;
  if (i >= sim.iPFE && sim.iPFE > 0) {
    const x = g.X(qFV(sim, sim.V[sim.iPFE])), y = g.Y(sim.F[sim.iPFE]);
    c.textAlign = 'left'; c.textBaseline = 'bottom';
    const ly = Math.max(y - 2, 14), tw = c.measureText('fluxo (L/s)').width;
    let lx = Math.min(x + 8, g.w - 92);
    if (ly < 40 && lx < 45 + tw + 8) lx = 45 + tw + 12; // não cobrir o título do eixo
    c.fillText(`PFE ${nf(sim.m.pfe, 1)} L/s`, lx, ly);
  }
  if (i >= sim.i1s && sim.i1s < sim.iFim) {
    const x = g.X(qFV(sim, sim.V[sim.i1s])), y = g.Y(sim.F[sim.i1s]);
    c.beginPath(); c.arc(x, y, 3, 0, 7); c.fill();
    c.textAlign = 'left'; c.textBaseline = 'bottom'; c.fillText('1 s', x + 5, y - 3);
  }
  const x = g.X(qFV(sim, sim.V[i])), y = g.Y(sim.F[i]);
  c.fillStyle = COR.acento; c.strokeStyle = COR.painel; c.lineWidth = 2;
  c.beginPath(); c.arc(x, y, 5, 0, 7); c.fill(); c.stroke();
}

function estaticoVT() {
  const g = GR.vt, c = g.est.getContext('2d');
  c.setTransform(g.dpr, 0, 0, g.dpr, 0, 0);
  c.clearRect(0, 0, g.w, g.h);
  if (st.aba === 'vol') return estaticoVol(g, c);
  const sims = todasSims();
  const xMax = clamp(Math.max(6, ...sims.map(s => s.m.tef)) + 0.7, 6.8, 16.2);
  const yMax = Math.max(pac.pred.cvf.P, prev.m.cvf, ...sims.map(s => s.m.cvf + Math.max(0, s.m.vbe))) * 1.12;
  const M = { l: 40, r: 10, t: 8, b: 26 }, w = g.w - M.l - M.r, h = g.h - M.t - M.b;
  const x0 = -0.5;
  g.X = t => M.l + (t - x0) / (xMax - x0) * w;
  g.Y = v => M.t + (yMax - v) / yMax * h;
  const sx = xMax > 10 ? 2 : 1, xs = [];
  for (let t = 0; t <= xMax; t += sx) xs.push([t, String(t)]);
  const sy = passoBonito(yMax, Math.max(3, h / 36)), ys = [];
  for (let v = 0; v <= yMax; v += sy) ys.push([v, nf(v, sy < 1 ? 1 : 0)]);
  eixos(c, g, M, xs, 'tempo (s)', ys, 'volume (L)');
  c.strokeStyle = alfa(COR.suave, 0.8); c.setLineDash([3, 4]); c.lineWidth = 1;
  c.fillStyle = COR.suave; c.font = FONTE; c.textAlign = 'left'; c.textBaseline = 'top';
  for (const t of [1, 6]) { const x = g.X(t); c.beginPath(); c.moveTo(x, M.t); c.lineTo(x, g.h - M.b); c.stroke(); c.fillText(`${t} s`, x + 3, M.t + 16); }
  c.setLineDash([5, 4]); c.strokeStyle = COR.prev; c.lineWidth = 1.6;
  c.beginPath();
  prev.T.forEach((t, k) => (k ? c.lineTo(g.X(t), g.Y(prev.U[k])) : c.moveTo(g.X(t), g.Y(prev.U[k]))));
  c.lineTo(g.X(xMax), g.Y(prev.U[prev.U.length - 1]));
  c.stroke(); c.setLineDash([]);
  for (const [lista, cor] of [[simsPre, COR.pre], [simsPos, COR.pos]]) {
    for (const s of lista) {
      if (atual && s === atual.sim) continue;
      c.strokeStyle = alfa(cor, 0.3); c.lineWidth = 1.3;
      tracoVT(c, g, s, s.iFim, 6);
    }
  }
  g.xMax = xMax;
  g.sujo = false;
}
function tracoVT(c, g, s, iAte, passo) {
  const b = s.base, V0 = s.V[b];
  c.beginPath();
  c.moveTo(g.X(s.t[b] - s.t0abs), g.Y(0));
  for (let k = b + passo; k < iAte; k += passo) c.lineTo(g.X(s.t[k] - s.t0abs), g.Y(V0 - s.V[k]));
  c.lineTo(g.X(s.t[iAte] - s.t0abs), g.Y(V0 - s.V[iAte]));
  c.stroke();
}
function estaticoVol(g, c) {
  const s = atual ? atual.sim : null, p = atual ? atual.pac : pacAtual();
  const dur = s ? s.dur : 25;
  const vMax = Math.max(p.TLC, p.tlcPrev) * 1.2;
  const M = { l: 40, r: 60, t: 8, b: 26 }, w = g.w - M.l - M.r, h = g.h - M.t - M.b;
  g.X = t => M.l + t / dur * w;
  g.Y = v => M.t + (vMax - v) / vMax * h;
  const xs = [], sx = passoBonito(dur, Math.max(3, w / 60));
  for (let t = 0; t <= dur; t += sx) xs.push([t, String(Math.round(t))]);
  const ys = [], sy = passoBonito(vMax, Math.max(3, h / 36));
  for (let v = 0; v <= vMax; v += sy) ys.push([v, nf(v, sy < 1 ? 1 : 0)]);
  eixos(c, g, M, xs, 'tempo (s)', ys, 'volume pulmonar (L)');
  c.fillStyle = alfa(COR.prev, 0.18);
  c.fillRect(M.l, g.Y(p.RV), w, g.Y(0) - g.Y(p.RV));
  c.font = FONTE; c.fillStyle = COR.suave; c.textAlign = 'left'; c.textBaseline = 'middle';
  c.fillText('VR: não sai na espirometria', M.l + 6, (g.Y(p.RV) + g.Y(0)) / 2);
  c.setLineDash([4, 4]); c.strokeStyle = alfa(COR.suave, 0.8); c.lineWidth = 1;
  for (const [v, txt] of [[p.TLC, 'CPT'], [p.FRC, 'CRF'], [p.RV, 'VR']]) {
    const y = g.Y(v);
    c.beginPath(); c.moveTo(M.l, y); c.lineTo(M.l + w, y); c.stroke();
    c.fillText(`${txt} ${nf(v, 1)}`, M.l + w + 10, y);
  }
  c.setLineDash([]);
  if (!s) { c.textAlign = 'center'; c.fillText('Faça uma manobra para ver o traçado', M.l + w / 2, M.t + h * 0.3); }
  g.sujo = false;
}
function seta(c, x, y1, y2, txt) {
  c.beginPath(); c.moveTo(x, y1); c.lineTo(x, y2); c.stroke();
  for (const [y, d] of [[y1, y1 < y2 ? 1 : -1], [y2, y1 < y2 ? -1 : 1]]) { c.beginPath(); c.moveTo(x - 4, y + 6 * d); c.lineTo(x, y); c.lineTo(x + 4, y + 6 * d); c.stroke(); }
  c.textAlign = 'left'; c.textBaseline = 'middle'; c.fillText(txt, x + 6, (y1 + y2) / 2);
}
function quadroVT(sim, i) {
  const g = GR.vt;
  medir(g);
  if (g.sujo) estaticoVT();
  const c = g.ctx;
  c.setTransform(1, 0, 0, 1, 0, 0);
  c.clearRect(0, 0, g.cv.width, g.cv.height);
  c.drawImage(g.est, 0, 0);
  if (!sim) return;
  c.setTransform(g.dpr, 0, 0, g.dpr, 0, 0);
  const cor = atual.fase === 'pos' ? COR.pos : COR.pre;
  c.font = FONTE; c.lineJoin = 'round';
  if (st.aba === 'vol') {
    const p = atual.pac;
    c.strokeStyle = cor; c.lineWidth = 2;
    c.beginPath(); c.moveTo(g.X(0), g.Y(sim.V[0]));
    for (let k = 3; k < i; k += 3) c.lineTo(g.X(sim.t[k]), g.Y(sim.V[k]));
    c.lineTo(g.X(sim.t[i]), g.Y(sim.V[i])); c.stroke();
    c.strokeStyle = alfa(COR.acento, 0.7); c.lineWidth = 1;
    c.beginPath(); c.moveTo(g.X(sim.t[i]), 8); c.lineTo(g.X(sim.t[i]), g.h - 26); c.stroke();
    c.fillStyle = COR.texto; c.strokeStyle = COR.texto; c.lineWidth = 1.2;
    if (sim.ini[1] > 0 && i > sim.ini[1]) seta(c, g.X(sim.t[Math.round(sim.ini[1] * 0.55)]), g.Y(p.FRC + p.VT * 1.02), g.Y(p.FRC), 'VC');
    if (i > sim.iSopro) seta(c, g.X(sim.t[sim.base]) - 8, g.Y(p.FRC), g.Y(sim.V[sim.base]), 'CI');
    if (i >= sim.iFim) seta(c, g.X(sim.t[sim.iFim]), g.Y(sim.V[sim.base]), g.Y(sim.V[sim.iFim]), 'CVF');
    c.fillStyle = COR.acento; c.beginPath(); c.arc(g.X(sim.t[i]), g.Y(sim.V[i]), 4.5, 0, 7); c.fill();
    return;
  }
  if (i < sim.iSopro) {
    c.fillStyle = COR.suave; c.textAlign = 'center'; c.textBaseline = 'middle';
    c.fillText('a curva começa no sopro', g.w / 2, g.h * 0.42);
    return;
  }
  const iAte = Math.min(i, sim.iFim);
  c.strokeStyle = cor; c.lineWidth = 2.6;
  tracoVT(c, g, sim, iAte, 2);
  const V0 = sim.V[sim.base], m = sim.m;
  // retroextrapolação
  if (i >= sim.iPFE) {
    const tP = sim.t[sim.iPFE] - sim.t0abs, vP = V0 - sim.V[sim.iPFE];
    c.strokeStyle = alfa(COR.acento, 0.85); c.lineWidth = 1.2;
    c.beginPath(); c.moveTo(g.X(-0.06), g.Y(-0.06 * m.pfe)); c.lineTo(g.X(tP + 0.12), g.Y(vP + 0.12 * m.pfe)); c.stroke();
    if (m.vbe > 0.04) {
      c.fillStyle = COR.acento; c.textAlign = 'left'; c.textBaseline = 'bottom';
      c.beginPath(); c.arc(g.X(0), g.Y(m.vbe), 3, 0, 7); c.fill();
      c.fillText(`VBE ${nf(m.vbe, 2)} L`, g.X(0) + 6, g.Y(m.vbe) - 2);
    }
  }
  c.fillStyle = COR.texto; c.strokeStyle = alfa(COR.texto, 0.55); c.lineWidth = 1; c.setLineDash([4, 3]);
  if (i >= sim.i1s) {
    const y = g.Y(m.vef1);
    c.beginPath(); c.moveTo(g.X(-0.5), y); c.lineTo(g.X(1), y); c.stroke();
    c.textAlign = 'left'; c.textBaseline = 'bottom'; c.fillText(`VEF1 ${nf(m.vef1, 2)} L`, g.X(1) + 5, y - 2);
  }
  if (i >= sim.iFim) {
    const y = g.Y(m.cvf);
    c.beginPath(); c.moveTo(g.X(-0.5), y); c.lineTo(g.X(m.tef), y); c.stroke();
    c.textAlign = 'right'; c.textBaseline = 'bottom';
    c.fillText(`CVF ${nf(m.cvf, 2)} L · TEF ${nf(m.tef, 1)} s`, Math.min(g.w - 12, g.X(m.tef)), y - 3);
  }
  c.setLineDash([]);
  const x = g.X(sim.t[iAte] - sim.t0abs), y = g.Y(V0 - sim.V[iAte]);
  c.fillStyle = COR.acento; c.strokeStyle = COR.painel; c.lineWidth = 2;
  c.beginPath(); c.arc(x, y, 5, 0, 7); c.fill(); c.stroke();
}

// ---------- laudo
function problemas(sim) {
  const q = E.avaliarManobra(sim), m = sim.m, out = [];
  if (!q.c.vbe) out.push(`início lento: VBE ${nf(m.vbe, 2)} L (limite ${nf(Math.max(0.05 * m.cvf, 0.1), 2)} L)`);
  if (!q.c.tosse) out.push('tosse no 1º segundo');
  if (!q.c.inicio) out.push(`inspiração incompleta: CVI − CVF = ${nf(sim.ins.fivc - m.cvf, 2)} L`);
  if (!q.c.continua) out.push('expiração interrompida');
  else if (!q.c.fim) out.push('sem platô e TEF < 15 s');
  return { q, out };
}
function rotuloQualidade(q) {
  if (q.aceitCVF && q.aceitVEF1) return ['aceitável', ''];
  if (q.aceitVEF1) return ['aceitável só para o VEF1', 'ruim'];
  if (q.utilVEF1) return ['utilizável', 'ruim'];
  return ['não aceitável', 'ruim'];
}
function mensagemManobra(sim, fase, n) {
  const { q, out } = problemas(sim), [rot, cl] = rotuloQualidade(q);
  const nome = `Manobra ${n} ${fase === 'pos' ? 'pós-BD' : 'pré-BD'}`;
  if (!cl) return `${nome}: aceitável. CVF ${nf(sim.m.cvf, 2)} L, VEF1 ${nf(sim.m.vef1, 2)} L, PFE ${nf(sim.m.pfe, 1)} L/s.`;
  return `${nome}: <span class="ruim">${rot}</span> (${out.join('; ')}).`;
}
function avisoQualidade(mel, n) {
  const gC = mel.grauCVF.g, gV = mel.grauVEF1.g;
  if (!mel.confiavel) {
    const falta = gC === 'F' && (gV === 'F' || gV === 'U') ? 'para a CVF e para o VEF1' : gC === 'F' ? 'para a CVF' : 'para o VEF1';
    return `Nenhuma manobra aceitável ${falta}. Não interprete este exame como diagnóstico: o problema está na técnica, não necessariamente no pulmão. Reoriente o paciente e repita.`;
  }
  if ('DE'.includes(gC) || 'DE'.includes(gV)) return `Qualidade limitada (grau ${gC} na CVF e ${gV} no VEF1): interprete com cautela e, se possível, faça mais manobras.`;
  if (n < 3) return `Só ${n} manobra${n > 1 ? 's' : ''} até agora: o ideal são pelo menos três aceitáveis e repetíveis.`;
  return '';
}
function textoGrau(nome, gr) {
  const d = gr.d === null ? '' : ` (diferença entre as duas maiores: ${nf(gr.d, 2)} L)`;
  return `${nome}: grau ${gr.g}${d}`;
}
function atualizarResultados() {
  const box = $('#res');
  if (!simsPre.length) {
    box.innerHTML = '<p class="vazio">Faça pelo menos uma manobra para ver o resultado. Como manda a ATS/ERS 2019, o laudo usa a maior CVF e o maior VEF1 entre as manobras aceitáveis, mesmo que venham de manobras diferentes.</p>';
    return;
  }
  const mel = E.melhores(simsPre), pos = simsPos.length ? E.melhores(simsPos) : null;
  const pr = pac.pred, it = E.interpretar(mel, pr, pos);
  const temPos = !!pos;
  const linhas = [
    { k: 'cvf', nome: 'CVF (L)', d: 2 }, { k: 'vef1', nome: 'VEF1 (L)', d: 2 }, { k: 'rel', nome: 'VEF1/CVF (%)', d: 0 },
    { k: 'pfe', nome: 'PFE (L/s)', d: 1 }, { k: 'fef', nome: 'FEF25–75% (L/s)', d: 2 }
  ];
  let h = '<div class="tab-wrap"><table class="tab"><thead><tr><th scope="col">Parâmetro</th><th scope="col">Pré-BD</th><th scope="col">Previsto</th><th scope="col">LIN</th><th scope="col">% prev.</th><th scope="col">Escore-z</th>' +
    (temPos ? '<th scope="col">Pós-BD</th><th scope="col">Variação</th>' : '') + '</tr></thead><tbody>';
  for (const l of linhas) {
    const v = mel[l.k], p = pr[l.k], z = E.escoreZ(p, v), baixo = v < p.lin;
    let var_ = '';
    if (temPos) {
      const dv = pos[l.k] - v;
      if (l.k === 'cvf' || l.k === 'vef1') var_ = `${sn(dv, 2)} L (${sn(100 * dv / p.P, 0)}% prev.)`;
      else if (l.k === 'rel') var_ = `${sn(dv, 0)} pontos`;
      else var_ = sn(dv, l.d);
    }
    h += `<tr><th scope="row">${l.nome}</th><td data-r="Pré-BD"${baixo ? ' class="baixo"' : ''}>${nf(v, l.d)}${baixo ? ' (abaixo do LIN)' : ''}</td>` +
      `<td data-r="Previsto">${nf(p.P, l.d)}</td><td data-r="LIN">${nf(p.lin, l.d)}</td>` +
      `<td data-r="% do previsto">${l.k === 'rel' ? '—' : nf(100 * v / p.P, 0)}</td><td data-r="Escore-z">${nf(z, 1)}</td>` +
      (temPos ? `<td data-r="Pós-BD"${pos[l.k] < p.lin ? ' class="baixo"' : ''}>${nf(pos[l.k], l.d)}</td><td data-r="Variação">${var_}</td>` : '') + '</tr>';
  }
  const extra = (nome, a, b) => `<tr class="sub"><th scope="row">${nome}</th><td data-r="Pré-BD">${a}</td><td></td><td></td><td></td><td></td>${temPos ? `<td data-r="Pós-BD">${b}</td><td></td>` : ''}</tr>`;
  h += extra('TEF (s)', nf(mel.tef, 1), temPos ? nf(pos.tef, 1) : '');
  h += extra('Índice de Empey', nf(mel.empey, 1), temPos ? nf(pos.empey, 1) : '');
  h += extra('FEF50%/FIF50%', mel.fif50 > 0 ? nf(mel.fef50 / mel.fif50, 2) : '—', temPos && pos.fif50 > 0 ? nf(pos.fef50 / pos.fif50, 2) : '');
  h += '</tbody></table></div>';
  if (pr.foraFaixa) h += '<p class="contagem" style="margin-top:6px">Previstos extrapolados: idade ou altura fora da faixa da amostra de Pereira (2007).</p>';

  // laudo
  let l = '<div class="bloco"><h3>Laudo</h3>';
  const av = avisoQualidade(mel, simsPre.length);
  if (av) l += `<p class="aviso">${av}</p>`;
  l += `<p>${it.frase}</p>`;
  if (it.notas.length) l += '<ul>' + it.notas.map(n => `<li>${n}</li>`).join('') + '</ul>';
  if (it.bd) {
    const b = it.bd;
    l += `<p>Após salbutamol 400 µg: VEF1 ${sn(b.dV, 2)} L (${sn(b.pV, 0)}% do previsto; ${sn(b.pB, 0)}% do basal) e CVF ${sn(b.dC, 2)} L (${sn(b.pC, 0)}% do previsto). `;
    l += b.ersats ? '<strong>Resposta significativa ao broncodilatador</strong> pelo critério ERS/ATS 2022 (aumento maior que 10% do previsto no VEF1 ou na CVF). ' : 'Sem resposta significativa pelo critério ERS/ATS 2022 (aumento de até 10% do previsto). ';
    l += `Pelo critério GINA (mais de 12% e mais de 200 mL em relação ao basal): ${b.gina ? 'positivo' : 'negativo'}.</p>`;
    if (it.padrao === 'obstrutivo') l += b.obstrPos ? '<p>A obstrução persiste após o broncodilatador.</p>' : '<p>A relação VEF1/CVF voltou ao normal após o broncodilatador: obstrução reversível.</p>';
    if (b.gold) l += `<p>VEF1/CVF pós-BD de ${nf(b.relPos / 100, 2)} (abaixo de 0,70): se o quadro clínico for de DPOC, estágio GOLD ${b.gold} (VEF1 pós-BD ${nf(b.goldPct, 0)}% do previsto).</p>`;
    if (pos && !pos.confiavel) l += '<p class="aviso">As manobras pós-BD não têm qualidade suficiente: a resposta ao broncodilatador não pode ser avaliada com segurança.</p>';
  } else if (it.padrao === 'obstrutivo' && !st.bd) l += '<p>Próximo passo: aplique o broncodilatador e repita as manobras para testar a reversibilidade.</p>';
  l += '</div>';

  // manobras
  const mpos = pos ? E.melhores(simsPos) : null;
  let q = '<div class="bloco"><h3>Manobras</h3>';
  q += `<p class="graus">${textoGrau('CVF', mel.grauCVF)}<br>${textoGrau('VEF1', mel.grauVEF1)}</p><ol class="manobras">`;
  const item = (s, fase, idx, melhorIdx) => {
    const { q: qq, out } = problemas(s), [rot, cl] = rotuloQualidade(qq);
    const cur = atual && atual.sim === s ? ' aria-current="true"' : '';
    return `<li><button type="button" class="man" data-f="${fase}" data-i="${idx}"${cur}><span class="mt">M${idx + 1} ${fase === 'pos' ? 'pós' : 'pré'}</span>` +
      `<span class="vals">CVF ${nf(s.m.cvf, 2)} · VEF1 ${nf(s.m.vef1, 2)} · PFE ${nf(s.m.pfe, 1)}</span>` +
      `<span class="tag ${cl}">${rot}</span>${out.map(o => `<span class="tag ruim">${o}</span>`).join('')}` +
      (idx === melhorIdx ? `<span class="tag ${fase === 'pos' ? 'pos' : ''}">melhor curva</span>` : '') + '</button></li>';
  };
  simsPre.forEach((s, k) => { q += item(s, 'pre', k, mel.melhor); });
  simsPos.forEach((s, k) => { q += item(s, 'pos', k, mpos.melhor); });
  q += '</ol><p class="contagem" style="margin-top:8px">Toque numa manobra para revê-la nos gráficos.</p></div>';
  box.innerHTML = `${h}<div class="res-grid" style="margin-top:14px"><div>${l}</div><div>${q}</div></div>`;
}

// ---------- controles
function atualizarBotoes() {
  const lista = st.bd ? simsPos : simsPre;
  $('#b-manobra').disabled = tocando || lista.length >= 8;
  $('#b-tres').disabled = tocando || lista.length >= 8;
  const bBD = $('#b-bd');
  bBD.disabled = tocando || st.bd || !simsPre.length;
  bBD.textContent = st.bd ? 'Broncodilatador aplicado' : 'Aplicar broncodilatador';
  $('#b-pausa').disabled = !atual || (!tocando && tAtual >= atual.sim.dur);
  $('#b-pausa').textContent = tocando ? 'Pausar' : 'Continuar';
  $('#b-repetir').disabled = !atual || tocando;
  $('#b-pular').disabled = !atual || tAtual >= atual.sim.dur;
  $('#tempo').disabled = !atual;
  let t = `Pré-BD: ${simsPre.length} manobra${simsPre.length === 1 ? '' : 's'}`;
  if (st.bd) t += ` · pós-BD: ${simsPos.length} manobra${simsPos.length === 1 ? '' : 's'} (salbutamol 400 µg)`;
  if (lista.length >= 8) t += ' · limite de 8 manobras nesta fase';
  $('#contagem').textContent = t;
}
function atualizarControles() {
  const C = E.CASOS[st.caso], des = !!st.desafio;
  $$('#casos .chip').forEach(b => b.setAttribute('aria-pressed', String(b.dataset.caso === st.caso)));
  $('#casos').hidden = des;
  $('#misterio').hidden = !des;
  const sv = $('#sevs');
  sv.textContent = '';
  if (C.sevs && !des) {
    C.sevs.forEach((nome, k) => {
      const b = document.createElement('button');
      b.type = 'button'; b.className = 'chip'; b.textContent = nome;
      b.setAttribute('aria-pressed', String(k === st.sev));
      b.addEventListener('click', () => { if (st.sev !== k) { st.sev = k; aplicarConfig(); } });
      sv.appendChild(b);
    });
  }
  sv.hidden = !C.sevs || des;
  const vs = $('#variante');
  $('#campo-var').hidden = !C.variantes || des;
  if (C.variantes) {
    vs.textContent = '';
    for (const k in C.variantes) { const o = document.createElement('option'); o.value = k; o.textContent = C.variantes[k]; vs.appendChild(o); }
    vs.value = st.variante;
  }
  $$('#sexo input').forEach(r => { r.checked = r.value === st.sexo; r.disabled = des; });
  for (const id of ['idade', 'alt', 'peso']) { const el = $('#' + id); el.value = st[id]; el.disabled = des; el.removeAttribute('aria-invalid'); }
  $('#vel').value = String(st.vel);
  $$('#p-fv [data-eixo]').forEach(b => b.setAttribute('aria-pressed', String(b.dataset.eixo === st.eixo)));
  $$('#p-vt [data-aba]').forEach(b => b.setAttribute('aria-pressed', String(b.dataset.aba === st.aba)));
  $('#nota-vt').textContent = st.aba === 'vol' ? 'Volumes absolutos do modelo, só para ensino: o espirômetro não mede VR, CRF nem CPT.' : 'Tempo zero retroextrapolado (ATS/ERS): a reta laranja é a tangente no pico.';
  const ff = $('#faixa-aviso');
  if (pac.pred.foraFaixa) {
    const fx_ = E.FAIXA[st.sexo];
    ff.textContent = `Fora da faixa da amostra de Pereira (2007) para ${st.sexo === 'M' ? 'homens' : 'mulheres'} (${fx_.idade[0]} a ${fx_.idade[1]} anos, ${fx_.alt[0]} a ${fx_.alt[1]} cm): previstos extrapolados.`;
    ff.hidden = false;
  } else ff.hidden = true;
  $('#banner-desafio').hidden = !des;
  $('#veu-pul').hidden = !des || !!(st.desafio && st.desafio.resposta);
  atualizarBotoes();
  atualizarDesafio();
}
let faseMostrada = -2;
function narracaoInicial() {
  faseMostrada = -2;
  $('#nar-tit').textContent = st.desafio ? 'Paciente misterioso' : 'Pronto para começar';
  $('#nar-txt').textContent = st.desafio
    ? 'Faça as manobras e observe as curvas e a qualidade de cada uma. O pulmão fica escondido até você responder.'
    : 'Clique em Fazer manobra. O paciente respira tranquilo, enche o peito até a CPT, sopra com toda a força e depois puxa o ar de volta. Acompanhe ao mesmo tempo o paciente, o pulmão por dentro e as curvas.';
  $('#msg-man').innerHTML = '';
  $$('#fases li').forEach(li => { li.classList.remove('atual', 'feita'); li.removeAttribute('aria-current'); });
  $('#tempo').value = 0;
  $('#tempo-txt').textContent = '—';
}
function atualizarLinhaTempo(sim, i) {
  const ph = sim.ph[i];
  if (ph !== faseMostrada) {
    faseMostrada = ph;
    const passo = FASE_PASSO[ph];
    $$('#fases li').forEach((li, k) => {
      li.classList.toggle('atual', k === passo); li.classList.toggle('feita', k < passo);
      if (k === passo) li.setAttribute('aria-current', 'step'); else li.removeAttribute('aria-current');
    });
    $('#nar-tit').textContent = FASE_NOME[ph];
    $('#nar-txt').textContent = narrar(ph, sim, atual.pac);
  }
  $('#tempo').value = Math.round(1000 * tAtual / sim.dur);
  $('#tempo-txt').textContent = `${nf(tAtual, 1)} s de ${nf(sim.dur, 1)} s`;
}
function aplicarConfig() {
  tocando = false; revisando = false;
  montarPaciente();
  simsPre = []; simsPos = []; st.bd = false;
  atual = null; tAtual = 0;
  st.base = 1 + Math.floor(Math.random() * 1e6);
  sujar();
  atualizarControles();
  atualizarResultados();
  narracaoInicial();
  renderTudo();
  loop();
}
function setCaso(caso, variante) {
  if (st.desafio) sairDesafio(false);
  st.caso = caso;
  st.sev = SEV_PADRAO[caso] || 0;
  st.variante = variante || VAR_PADRAO[caso] || null;
  Object.assign(st, E.CASOS[caso].demo);
  aplicarConfig();
}

function fazerManobra(instantanea) {
  if (tocando) return;
  if (atual && atual.novo) concluir();
  const fase = st.bd ? 'pos' : 'pre', lista = st.bd ? simsPos : simsPre;
  if (lista.length >= 8) return;
  const p = pacAtual(), n = lista.length + 1;
  const sim = prepararSim(E.simular(p, semente(fase, lista.length)));
  sim.pacRef = p;
  atual = { sim, fase, n, pac: p, novo: true };
  tAtual = 0; revisando = false; faseMostrada = -2;
  sujar();
  $('#msg-man').textContent = `Manobra ${n} ${fase === 'pos' ? 'pós-BD' : 'pré-BD'} em andamento…`;
  if (instantanea || reduz.matches) {
    tAtual = sim.dur;
    concluir();
    renderTudo();
  } else {
    tocando = true;
    atualizarBotoes();
    loop();
  }
}
function concluir() {
  if (!atual || !atual.novo) return;
  atual.novo = false;
  (atual.fase === 'pos' ? simsPos : simsPre).push(atual.sim);
  tocando = false;
  sujar();
  atualizarResultados();
  atualizarBotoes();
  $('#msg-man').innerHTML = mensagemManobra(atual.sim, atual.fase, atual.n);
}
function gerarTres() {
  if (tocando) return;
  for (let k = 0; k < 3; k++) {
    const lista = st.bd ? simsPos : simsPre;
    if (lista.length >= 8) break;
    fazerManobra(true);
  }
  revisando = false;
  renderTudo();
  loop();
}
function aplicarBD() {
  if (st.bd || !simsPre.length || tocando) return;
  st.bd = true;
  pacBD = null;
  montarIdle();
  sujar();
  atualizarBotoes();
  atualizarResultados();
  $('#msg-man').textContent = 'Salbutamol 400 µg aplicado. No laboratório espera-se de 10 a 15 minutos; aqui o efeito é imediato. As próximas manobras são pós-BD.';
  renderTudo();
  loop();
}
function rever(fase, idx) {
  const s = (fase === 'pos' ? simsPos : simsPre)[idx];
  if (!s || tocando) return;
  atual = { sim: s, fase, n: idx + 1, pac: s.pacRef || (fase === 'pos' ? pacAtual() : pac), novo: false };
  tAtual = s.dur; revisando = false; faseMostrada = -2;
  sujar();
  $('#msg-man').innerHTML = mensagemManobra(s, fase, idx + 1);
  atualizarBotoes();
  atualizarResultados();
  renderTudo();
  loop();
  $('#sim').scrollIntoView({ behavior: reduz.matches ? 'auto' : 'smooth', block: 'start' });
}

// ---------- desafio
const POOL = [
  { caso: 'normal' }, { caso: 'normal' }, { caso: 'normal' },
  { caso: 'asma', sev: 0 }, { caso: 'asma', sev: 1 }, { caso: 'asma', sev: 2 },
  { caso: 'dpoc', sev: 0 }, { caso: 'dpoc', sev: 1 }, { caso: 'dpoc', sev: 2 }, { caso: 'dpoc', sev: 3 },
  { caso: 'fibrose', sev: 0 }, { caso: 'fibrose', sev: 1 }, { caso: 'fibrose', sev: 2 },
  { caso: 'vas', sev: 1, variante: 'fixa' }, { caso: 'vas', sev: 2, variante: 'extra' }, { caso: 'vas', sev: 2, variante: 'intra' },
  { caso: 'erros', variante: 'hesitacao' }, { caso: 'erros', variante: 'tosse' }, { caso: 'erros', variante: 'precoce' }, { caso: 'erros', variante: 'incompleta' }
];
const IDADES = { normal: [22, 75], asma: [26, 50], dpoc: [55, 80], fibrose: [55, 78], vas: [26, 65], erros: [26, 65] };
const RESPOSTAS = [
  ['normal', 'Normal'],
  ['asma', 'Obstrutivo com resposta ao broncodilatador'],
  ['dpoc', 'Obstrutivo sem resposta significativa ao broncodilatador'],
  ['restritivo', 'Restritivo provável (confirmar com CPT)'],
  ['vas', 'Obstrução de via aérea central'],
  ['erro', 'Exame sem qualidade (erro técnico)']
];
const GABARITO = { normal: 'normal', asma: 'asma', dpoc: 'dpoc', fibrose: 'restritivo', vas: 'vas', erros: 'erro' };
const PISTAS = {
  normal: 'VEF1, CVF e VEF1/CVF acima do LIN e alça parecida com a prevista.',
  asma: 'VEF1/CVF abaixo do LIN, alça côncava e aumento importante do VEF1 depois do broncodilatador.',
  dpoc: 'VEF1/CVF abaixo do LIN, alça escavada, expiração longa e pouca resposta ao broncodilatador.',
  fibrose: 'CVF abaixo do LIN com VEF1/CVF normal ou alta, e alça pequena e estreita. A confirmação exige medir a CPT.',
  vas: 'Platô na alça (expiratória, inspiratória ou nas duas) e índice de Empey ou razão FEF50%/FIF50% alterados; o VEF1/CVF pode até ser normal.',
  erros: 'As manobras não cumprem os critérios de aceitabilidade: antes de interpretar, é preciso repetir com boa técnica.'
};
function novoDesafio() {
  if (!st.desafio) st.antes = { caso: st.caso, sev: st.sev, variante: st.variante, sexo: st.sexo, idade: st.idade, alt: st.alt, peso: st.peso };
  const R = Math.random, c = POOL[Math.floor(R() * POOL.length)];
  const sexo = R() < 0.5 ? 'M' : 'F', [i0, i1] = IDADES[c.caso];
  const alt = sexo === 'M' ? Math.round(162 + R() * 26) : Math.round(152 + R() * 22);
  const peso = Math.round((20 + R() * 8) * (alt / 100) * (alt / 100));
  st.desafio = { caso: c.caso, sev: c.sev || 0, variante: c.variante || null, resposta: null };
  Object.assign(st, { caso: c.caso, sev: c.sev || 0, variante: c.variante || null, sexo, idade: Math.round(i0 + R() * (i1 - i0)), alt, peso });
  aplicarConfig();
  $('#sim').scrollIntoView({ behavior: reduz.matches ? 'auto' : 'smooth', block: 'start' });
}
function sairDesafio(reaplicar = true) {
  if (!st.desafio) return;
  st.desafio = null;
  if (st.antes) Object.assign(st, st.antes);
  st.antes = null;
  if (reaplicar) aplicarConfig();
}
function atualizarDesafio() {
  const d = st.desafio, box = $('#respostas'), ret = $('#retorno');
  $('#placar').textContent = st.placar.n ? `Acertos: ${st.placar.ok} de ${st.placar.n}` : '';
  $('#b-desafio').textContent = d ? 'Sortear outro paciente' : 'Começar um desafio';
  if (!d) { box.textContent = ''; ret.textContent = ''; return; }
  box.textContent = '';
  for (const [k, txt] of RESPOSTAS) {
    const b = document.createElement('button');
    b.type = 'button'; b.className = 'resp'; b.textContent = txt;
    b.setAttribute('aria-pressed', String(d.resposta === k));
    b.disabled = !!d.resposta;
    b.addEventListener('click', () => responder(k));
    box.appendChild(b);
  }
  if (!d.resposta) { ret.textContent = ''; return; }
  const C = E.CASOS[d.caso], certo = GABARITO[d.caso] === d.resposta;
  let nome = C.nome;
  if (C.sevs) nome += ` (${C.sevs[d.sev]})`;
  if (C.variantes && d.variante) nome += `: ${C.variantes[d.variante].toLowerCase()}`;
  const quem = `${st.sexo === 'M' ? 'homem' : 'mulher'}, ${st.idade} anos, ${st.alt} cm`;
  const certaTxt = RESPOSTAS.find(r => r[0] === GABARITO[d.caso])[1];
  ret.innerHTML = `<p><strong>${certo ? 'Acertou.' : 'Não foi desta vez.'}</strong> Era ${nome} (${quem}). Resposta esperada: ${certaTxt}.</p><p>${PISTAS[d.caso]}</p>` +
    '<p class="respostas"><button type="button" class="btn primario" id="b-prox">Próximo paciente</button><button type="button" class="btn" id="b-sair2">Sair do desafio</button></p>';
  $('#b-prox').addEventListener('click', novoDesafio);
  $('#b-sair2').addEventListener('click', () => sairDesafio(true));
}
function responder(k) {
  const d = st.desafio;
  if (!d || d.resposta) return;
  d.resposta = k;
  st.placar.n++;
  if (GABARITO[d.caso] === k) st.placar.ok++;
  $('#veu-pul').hidden = true;
  faseMostrada = -2;
  atualizarDesafio();
  renderTudo();
}

// ---------- animação
let raf = 0, tAnt = 0;
const idleAtivo = () => !reduz.matches && !tocando && !revisando && simVisivel && !document.hidden;
function loop() {
  if (!raf) { tAnt = performance.now(); raf = requestAnimationFrame(quadro); }
}
function quadro(agora) {
  raf = 0;
  const dt = Math.min(0.05, Math.max(0, (agora - tAnt) / 1000));
  tAnt = agora;
  let seguir = false;
  if (tocando && atual) {
    const dts = dt * st.vel;
    tAtual = Math.min(atual.sim.dur, tAtual + dts);
    const i = indice(atual.sim, tAtual);
    avancar(dts, atual.sim.F[i]);
    if (tAtual >= atual.sim.dur) concluir();
    render();
    seguir = tocando;
  }
  if (idleAtivo()) {
    tIdle = (tIdle + dt) % idleDur;
    const i = indice(idle, tIdle);
    avancar(dt, idle.F[i]);
    desenharPaciente(idle, i, idlePac);
    desenharPulmao(idle, i, idlePac);
    seguir = true;
  }
  if (seguir) raf = requestAnimationFrame(quadro);
}
function avancar(dt, F) {
  desloc = (desloc + Math.sign(F) * 0.35 * Math.pow(Math.abs(F), 0.75) * dt + 10) % 1;
  deslocVia = (deslocVia + Math.sign(F) * 0.25 * Math.pow(Math.abs(F), 0.7) * dt + 10) % 1;
  angTurb = (angTurb + F * dt * 300) % 360;
}
function render() {
  const sim = atual ? atual.sim : null;
  if (sim) {
    const i = indice(sim, tAtual);
    if (tocando || revisando || reduz.matches) { desenharPaciente(sim, i, atual.pac); desenharPulmao(sim, i, atual.pac); }
    quadroFV(sim, i); quadroVT(sim, i);
    atualizarLinhaTempo(sim, i);
  } else { quadroFV(null, 0); quadroVT(null, 0); }
}
function renderTudo() {
  render();
  if (!atual || !(tocando || revisando || reduz.matches)) {
    const i = indice(idle, tIdle);
    desenharPaciente(idle, i, idlePac);
    desenharPulmao(idle, i, idlePac);
  }
  atualizarBotoes();
}

// ---------- persistência (estado salvo pelo hospedeiro)
function instantaneo() {
  return {
    v: 1, caso: st.caso, sev: st.sev, variante: st.variante, sexo: st.sexo, idade: st.idade, alt: st.alt, peso: st.peso,
    vel: st.vel, eixo: st.eixo, aba: st.aba, base: st.base, bd: st.bd, nPre: simsPre.length, nPos: simsPos.length,
    placar: st.placar, desafio: st.desafio, antes: st.antes
  };
}
function restaurar(d) {
  if (!d || d.v !== 1 || !E.CASOS[d.caso]) return false;
  const num = (x, a, b) => Number.isFinite(x) && x >= a && x <= b;
  const C = E.CASOS[d.caso];
  st.caso = d.caso;
  st.sev = C.sevs && num(d.sev, 0, C.sevs.length - 1) ? d.sev : 0;
  st.variante = C.variantes && C.variantes[d.variante] ? d.variante : VAR_PADRAO[d.caso] || null;
  st.sexo = d.sexo === 'M' ? 'M' : 'F';
  st.idade = num(d.idade, 18, 90) ? d.idade : C.demo.idade;
  st.alt = num(d.alt, 130, 205) ? d.alt : C.demo.alt;
  st.peso = num(d.peso, 35, 160) ? d.peso : C.demo.peso;
  if ([0.25, 0.5, 1, 2, 4].includes(d.vel)) st.vel = d.vel;
  st.eixo = d.eixo === 'absoluto' ? 'absoluto' : 'exalado';
  st.aba = d.aba === 'vol' ? 'vol' : 'vt';
  if (num(d.base, 1, 1e7)) st.base = d.base;
  if (d.placar && num(d.placar.n, 0, 1e5) && num(d.placar.ok, 0, d.placar.n)) st.placar = { ok: d.placar.ok, n: d.placar.n };
  if (d.desafio && E.CASOS[d.desafio.caso]) {
    st.desafio = { caso: d.desafio.caso, sev: d.desafio.sev || 0, variante: d.desafio.variante || null, resposta: RESPOSTAS.some(r => r[0] === d.desafio.resposta) ? d.desafio.resposta : null };
    st.antes = d.antes && E.CASOS[d.antes.caso] ? d.antes : null;
  }
  montarPaciente();
  const nPre = num(d.nPre, 0, 8) ? d.nPre : 0, nPos = num(d.nPos, 0, 8) ? d.nPos : 0;
  for (let n = 0; n < nPre; n++) { const s = prepararSim(E.simular(pac, semente('pre', n))); s.pacRef = pac; simsPre.push(s); }
  if (d.bd && nPre > 0) {
    st.bd = true;
    for (let n = 0; n < nPos; n++) { const s = prepararSim(E.simular(pacAtual(), semente('pos', n))); s.pacRef = pacAtual(); simsPos.push(s); }
    montarIdle();
  }
  const ult = simsPos.length ? ['pos', simsPos] : simsPre.length ? ['pre', simsPre] : null;
  if (ult) {
    const s = ult[1][ult[1].length - 1];
    atual = { sim: s, fase: ult[0], n: ult[1].length, pac: ult[0] === 'pos' ? pacAtual() : pac, novo: false };
    tAtual = s.dur;
  }
  return true;
}

// ---------- início
function ligar() {
  $$('#casos .chip').forEach(b => b.addEventListener('click', () => { if (b.dataset.caso !== st.caso || st.desafio) setCaso(b.dataset.caso); }));
  $('#variante').addEventListener('change', e => { st.variante = e.target.value; aplicarConfig(); });
  $$('#sexo input').forEach(r => r.addEventListener('change', () => { if (r.checked) { st.sexo = r.value; aplicarConfig(); } }));
  const lim = { idade: [18, 90], alt: [130, 205], peso: [35, 160] };
  let espera = 0;
  for (const id of ['idade', 'alt', 'peso']) {
    const el = $('#' + id);
    const ler = () => {
      const v = Math.round(Number(el.value)), [a, b] = lim[id];
      if (!Number.isFinite(v) || v < a || v > b || el.value === '') { el.setAttribute('aria-invalid', 'true'); return; }
      el.removeAttribute('aria-invalid');
      if (v !== st[id]) { st[id] = v; aplicarConfig(); }
    };
    el.addEventListener('input', () => { clearTimeout(espera); espera = setTimeout(ler, 450); });
    el.addEventListener('change', () => { clearTimeout(espera); ler(); });
    el.addEventListener('blur', () => { if (el.getAttribute('aria-invalid')) { el.value = st[id]; el.removeAttribute('aria-invalid'); } });
  }
  $('#vel').addEventListener('change', e => { st.vel = Number(e.target.value) || 1; });
  $('#b-manobra').addEventListener('click', () => fazerManobra(false));
  $('#b-tres').addEventListener('click', gerarTres);
  $('#b-bd').addEventListener('click', aplicarBD);
  $('#b-novo').addEventListener('click', () => { if (st.desafio) novoDesafio(); else aplicarConfig(); });
  $('#b-pausa').addEventListener('click', () => {
    if (!atual) return;
    if (tocando) { tocando = false; revisando = true; } else if (tAtual < atual.sim.dur) { tocando = true; revisando = false; }
    atualizarBotoes(); renderTudo(); loop();
  });
  $('#b-repetir').addEventListener('click', () => {
    if (!atual || tocando) return;
    tAtual = 0; faseMostrada = -2;
    if (reduz.matches) { revisando = true; renderTudo(); return; }
    tocando = true; revisando = false; atualizarBotoes(); loop();
  });
  $('#b-pular').addEventListener('click', () => {
    if (!atual) return;
    tAtual = atual.sim.dur;
    if (atual.novo) concluir();
    tocando = false; revisando = false;
    renderTudo(); loop();
  });
  $('#tempo').addEventListener('input', e => {
    if (!atual) return;
    if (atual.novo) { tocando = false; }
    tocando = false; revisando = true;
    tAtual = Number(e.target.value) / 1000 * atual.sim.dur;
    if (atual.novo && tAtual >= atual.sim.dur) concluir();
    renderTudo();
  });
  $$('#p-fv [data-eixo]').forEach(b => b.addEventListener('click', () => { st.eixo = b.dataset.eixo; atualizarControles(); sujar(); renderTudo(); }));
  $$('#p-vt [data-aba]').forEach(b => b.addEventListener('click', () => { st.aba = b.dataset.aba; atualizarControles(); sujar(); renderTudo(); }));
  $('#res').addEventListener('click', e => {
    const b = e.target.closest('.man');
    if (b) rever(b.dataset.f, Number(b.dataset.i));
  });
  $$('[data-ir]').forEach(b => b.addEventListener('click', () => { setCaso(b.dataset.ir); $('#sim').scrollIntoView({ behavior: reduz.matches ? 'auto' : 'smooth' }); }));
  $$('[data-erro]').forEach(b => b.addEventListener('click', () => { setCaso('erros', b.dataset.erro); $('#sim').scrollIntoView({ behavior: reduz.matches ? 'auto' : 'smooth' }); }));
  $('#b-desafio').addEventListener('click', novoDesafio);
  $('#b-sair').addEventListener('click', () => sairDesafio(true));

  new ResizeObserver(() => renderTudo()).observe($('#cv-fv'));
  new ResizeObserver(() => renderTudo()).observe($('#cv-vt'));
  new IntersectionObserver(es => { simVisivel = es.some(x => x.isIntersecting); if (simVisivel) loop(); }).observe($('.palco'));
  document.addEventListener('visibilitychange', () => { if (!document.hidden) loop(); });
  const tema = () => { lerCores(); sujar(); renderTudo(); };
  new MutationObserver(tema).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme', 'class', 'style'] });
  matchMedia('(prefers-color-scheme: dark)').addEventListener('change', tema);
  reduz.addEventListener('change', () => { renderTudo(); loop(); });
}

function start(salvo) {
  iniciarPaciente();
  iniciarPulmao();
  GR.fv = criarGrafico('cv-fv');
  GR.vt = criarGrafico('cv-vt');
  lerCores();
  if (!restaurar(salvo)) { Object.assign(st, E.CASOS[st.caso].demo); montarPaciente(); }
  ligar();
  atualizarControles();
  atualizarResultados();
  narracaoInicial();
  if (atual) $('#msg-man').innerHTML = mensagemManobra(atual.sim, atual.fase, atual.n);
  renderTudo();
  loop();
  window.claude?.hot?.snapshot?.(instantaneo);
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { sujar(); renderTudo(); });
}

const hot = window.claude?.hot;
if (hot?.ready) hot.ready(d => start(d || {}));
else start(hot?.data ?? {});
}
