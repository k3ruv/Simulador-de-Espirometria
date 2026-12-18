/*
 * Simulador de espirometria — modelo fisiológico (sem DOM, roda no navegador e no Node).
 *
 * Valores previstos: Pereira CAC, Sato T, Rodrigues SC. Novos valores de referência para
 * espirometria forçada em brasileiros adultos de raça branca. J Bras Pneumol 2007;33(4):397-406
 * (tabelas 3 e 4; LIN = percentil 5 dos resíduos).
 * Qualidade: ATS/ERS 2019 (Graham et al.). Interpretação: ERS/ATS 2022 (Stanojevic et al.).
 *
 * A curva expiratória máxima é um envelope fluxo × volume, F = A·(1−x)·e^(−βx), onde x é a
 * fração da capacidade vital já exalada. β < 0 deixa a curva convexa (restrição), β > 0 côncava
 * (obstrução). A, β e o volume do envelope são calibrados para que a manobra simulada produza
 * a CVF, o VEF1 e o PFE pedidos; os números mostrados saem sempre da curva simulada.
 */
(function (root) {
  'use strict';

  const DT = 0.002; // passo de integração (s)
  const Z5 = 1.645;

  // ---------- Pereira 2007: P = a·altura(cm) + b·idade + c·peso + k (lineares); ln P = a·ln(alt) + b·ln(idade) + k (log)
  const EQ = {
    M: {
      cvf: { a: 0.0599, b: -0.0213, c: -0.0106, k: -3.748, d: 0.91 },
      vef1: { a: 0.0398, b: -0.0257, c: -0.0077, k: -1.201, d: 0.76 },
      rel: { a: -0.175, b: -0.197, c: 0, k: 120.3, d: 7.6 },
      pfe: { a: 0.830, b: -0.114, k: -1.43, f: 0.76 },
      fef: { a: 0, b: -0.687, k: 3.93, f: 0.59 }
    },
    F: {
      cvf: { a: 0.0441, b: -0.0189, c: 0, k: -2.848, d: 0.64 },
      vef1: { a: 0.0314, b: -0.0203, c: 0, k: -1.353, d: 0.61 },
      rel: { a: -0.140, b: -0.158, c: 0, k: 111.5, d: 8.5 },
      pfe: { a: 1.442, b: -0.125, k: -4.863, f: 0.75 },
      fef: { a: 0.998, b: -0.588, k: -1.852, f: 0.57 }
    }
  };
  const FAIXA = { M: { idade: [26, 86], alt: [152, 192] }, F: { idade: [20, 85], alt: [137, 182] } };

  function previstos(sexo, idade, alt, peso) {
    const e = EQ[sexo], o = {};
    for (const k of ['cvf', 'vef1', 'rel']) {
      const q = e[k], P = q.a * alt + q.b * idade + q.c * peso + q.k;
      o[k] = { P, lin: P - q.d, sd: q.d / Z5, log: false };
    }
    for (const k of ['pfe', 'fef']) {
      const q = e[k], P = Math.exp(q.a * Math.log(alt) + q.b * Math.log(idade) + q.k);
      o[k] = { P, lin: P * q.f, sd: -Math.log(q.f) / Z5, log: true };
    }
    const fx = FAIXA[sexo];
    o.foraFaixa = idade < fx.idade[0] || idade > fx.idade[1] || alt < fx.alt[0] || alt > fx.alt[1];
    o.faixa = fx;
    return o;
  }
  // Escore-z aproximado a partir do LIN (assume resíduos normais: LIN = previsto − 1,645 DP)
  const escoreZ = (p, x) => (p.log ? Math.log(x / p.P) / p.sd : (x - p.P) / p.sd);

  // ---------- Casos clínicos
  const pick = (a, s) => (Array.isArray(a) ? a[Math.min(s, a.length - 1)] : a);
  const CASOS = {
    normal: {
      nome: 'Normal', sevs: null,
      demo: { sexo: 'F', idade: 24, alt: 165, peso: 60 },
      alvo: { cvf: 1.02, vef1: 1.02, pfe: 1.0 },
      vol: { tlc: 1, frc: 0.32, vt: 0.5, ti: 1.3, te: 1.9 },
      fis: { pel: 30, raw: 2, res: [0.08, 0.14, 0.18, 0.25, 0.35], colapso: 1, lum: 1, parede: 1, muco: 0, quebra: 0, alv: 'normal', pif: 1 },
      bd: { cvf: 1.01, vef1: 1.03, pfe: 1.03, lum: 1.02 }
    },
    asma: {
      nome: 'Asma', sevs: ['Leve', 'Moderada', 'Grave'],
      demo: { sexo: 'M', idade: 28, alt: 178, peso: 74 },
      alvo: { cvf: [0.97, 0.88, 0.75], vef1: [0.80, 0.63, 0.46], pfe: [0.80, 0.62, 0.45] },
      vol: { tlc: [1.0, 1.03, 1.08], frc: [0.36, 0.42, 0.5], vt: 0.5, ti: 1.2, te: 2.2 },
      betaMax: 7,
      fis: { pel: [28, 26, 23], raw: [4, 6, 9], res: [0.2, 0.3, 0.2, 0.12, 0.18], colapso: 1.2, lum: [0.78, 0.62, 0.48], parede: [1.6, 2.0, 2.4], muco: [0.25, 0.55, 0.9], quebra: 0.2, alv: 'normal', pif: [0.95, 0.88, 0.8] },
      bd: { cvf: [1.03, 1.07, 1.12], vef1: [1.16, 1.24, 1.30], pfe: [1.12, 1.2, 1.25], lum: 1.32 }
    },
    dpoc: {
      nome: 'DPOC (enfisema)', sevs: ['GOLD 1', 'GOLD 2', 'GOLD 3', 'GOLD 4'],
      demo: { sexo: 'M', idade: 68, alt: 170, peso: 65 },
      alvo: { cvf: [1.02, 0.88, 0.75, 0.60], vef1: [0.86, 0.62, 0.40, 0.25], pfe: [0.72, 0.52, 0.36, 0.26] },
      vol: { tlc: [1.05, 1.10, 1.18, 1.25], frc: [0.42, 0.52, 0.64, 0.74], vt: 0.5, ti: 1.1, te: 2.4 },
      fis: { pel: [18, 15, 12, 10], raw: [4, 6, 8, 10], res: [0.35, 0.25, 0.15, 0.10, 0.15], colapso: [1.6, 1.9, 2.2, 2.5], lum: [0.9, 0.85, 0.8, 0.75], parede: 1.3, muco: 0.2, quebra: [0.35, 0.5, 0.65, 0.75], alv: 'enfisema', pif: [0.92, 0.85, 0.78, 0.7] },
      bd: { cvf: [1.03, 1.05, 1.08, 1.10], vef1: [1.05, 1.06, 1.07, 1.08], pfe: 1.05, lum: 1.05 }
    },
    fibrose: {
      nome: 'Fibrose pulmonar', sevs: ['Leve', 'Moderada', 'Grave'],
      demo: { sexo: 'F', idade: 64, alt: 158, peso: 62 },
      alvo: { cvf: [0.76, 0.58, 0.42], vef1: [0.84, 0.66, 0.49], pfe: [0.92, 0.80, 0.66] },
      vol: { tlc: [0.75, 0.60, 0.47], frc: 0.32, vt: [0.42, 0.36, 0.3], ti: [1.0, 0.9, 0.8], te: [1.4, 1.2, 1.05] },
      fis: { pel: [42, 52, 62], raw: 2.5, res: [0.06, 0.1, 0.16, 0.26, 0.42], colapso: 0.6, lum: 1.05, parede: 1.1, muco: 0, quebra: 0, alv: 'fibrose', fib: [0.45, 0.7, 1], pif: [0.9, 0.8, 0.7] },
      bd: { cvf: 1.0, vef1: 1.01, pfe: 1.01, lum: 1 }
    },
    vas: {
      nome: 'Via aérea central', sevs: ['Leve', 'Moderada', 'Grave'],
      variantes: { fixa: 'Fixa (estenose traqueal)', extra: 'Variável extratorácica', intra: 'Variável intratorácica' },
      demo: { sexo: 'F', idade: 35, alt: 168, peso: 70 },
      alvo: { cvf: 0.98, vef1: 0.98, pfe: 1.0 },
      vol: { tlc: 1, frc: 0.33, vt: 0.5, ti: 1.4, te: 2.0 },
      fis: { pel: 30, raw: [5, 9, 15], res: [0.05, 0.08, 0.1, 0.12, 0.65], colapso: 1, lum: 1, parede: 1, muco: 0, quebra: 0, alv: 'normal', pif: 1 },
      cap: [4.6, 3.0, 1.9],
      bd: { cvf: 1.0, vef1: 1.0, pfe: 1.0, lum: 1 }
    },
    erros: {
      nome: 'Erros técnicos', sevs: null,
      variantes: { hesitacao: 'Início hesitante', tosse: 'Tosse no 1º segundo', precoce: 'Término precoce', incompleta: 'Inspiração incompleta', submaximo: 'Esforço submáximo' },
      demo: { sexo: 'M', idade: 30, alt: 175, peso: 75 },
      alvo: { cvf: 1.0, vef1: 1.0, pfe: 1.0 },
      vol: { tlc: 1, frc: 0.32, vt: 0.5, ti: 1.3, te: 1.9 },
      fis: { pel: 30, raw: 2, res: [0.08, 0.14, 0.18, 0.25, 0.35], colapso: 1, lum: 1, parede: 1, muco: 0, quebra: 0, alv: 'normal', pif: 1 },
      erro: {
        hesitacao: { hesita: 0.5 },
        tosse: { tosses: [0.42, 0.8] },
        precoce: { stopAt: 1.7 },
        incompleta: { deficit: 0.75 },
        submaximo: { tauR: 0.12, esforco: 0.55 }
      },
      bd: { cvf: 1.0, vef1: 1.0, pfe: 1.0, lum: 1 }
    }
  };
  const resolve = (obj, s) => { const o = {}; for (const k in obj) o[k] = Array.isArray(obj[k]) && k !== 'res' ? pick(obj[k], s) : obj[k]; return o; };

  // ---------- Utilidades
  function rng(seed) {
    let a = seed >>> 0;
    return () => { a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  }
  function gauss(r) { let u = 0; while (!u) u = r(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * r()); }
  function interp(X, Y, x) {
    const n = X.length;
    if (x <= X[0]) return Y[0];
    if (x >= X[n - 1]) return Y[n - 1];
    let lo = 0, hi = n - 1;
    while (hi - lo > 1) { const m = (lo + hi) >> 1; if (X[m] <= x) lo = m; else hi = m; }
    return Y[lo] + (Y[hi] - Y[lo]) * (x - X[lo]) / (X[hi] - X[lo]);
  }
  const clamp = (x, a, b) => Math.max(a, Math.min(b, x));

  // ---------- Expiração forçada a partir da CPT (u = volume exalado desde a CPT verdadeira)
  // o: { tauR, deficit, capE, esforco (L/s), tosses: [s], stopAt }
  const envelope = (env, x) => env.A * (1 - x) * (env.c + (1 - env.c) * Math.exp(-env.beta * x));
  function expForcada(env, o) {
    const VCe = env.VCe, tauR = o.tauR || 0.035;
    const nSeg = Math.round(1 / DT), u0 = o.deficit || 0;
    const T = [0], U = [0], F = [0];
    let u = u0, fim = '';
    for (let i = 1; ; i++) {
      const t = i * DT, x = Math.min(u / VCe, 1);
      let f;
      if (o.hesita) {
        // início hesitante: sopro fraco (~0,9 L/s) antes da explosão
        const th = o.hesita, fh = 0.9 * Math.min(1, t / 0.15);
        f = t < th ? fh : Math.max(fh, envelope(env, x) * (1 - Math.exp(-(t - th) / tauR)));
      } else f = envelope(env, x) * (1 - Math.exp(-t / tauR));
      if (o.esforco) f = Math.min(f, o.esforco);
      if (o.capE) f = Math.min(f, o.capE);
      if (o.tosses) for (const tc of o.tosses) { const d = t - tc; if (d >= 0 && d < 0.06) f *= 0.08; else if (d >= 0.06 && d < 0.1) f *= 1.5; }
      if (o.stopAt && t > o.stopAt) f *= Math.max(0, 1 - (t - o.stopAt) / 0.04);
      u = Math.min(u + f * DT, VCe);
      T.push(t); U.push(u - u0); F.push(f);
      if (o.stopAt && t > o.stopAt + 0.04) { fim = 'interrompida'; break; }
      if (i > nSeg && U[i - nSeg] > U[i] - 0.025) { fim = 'platô'; break; }
      if (t >= 15.2) { fim = '15 s'; break; }
    }
    return { T, U, F, fim };
  }

  function metricas(T, U, F, fim) {
    const n = T.length;
    let iP = 0;
    for (let i = 1; i < n; i++) if (F[i] > F[iP]) iP = i;
    const pfe = F[iP], t0 = T[iP] - U[iP] / pfe, cvf = U[n - 1];
    const tV = v => { for (let i = 1; i < n; i++) if (U[i] >= v) return T[i - 1] + (T[i] - T[i - 1]) * (v - U[i - 1]) / ((U[i] - U[i - 1]) || 1e-9); return T[n - 1]; };
    const fV = v => { for (let i = 1; i < n; i++) if (U[i] >= v) return F[i]; return 0; };
    const t25 = tV(0.25 * cvf), t75 = tV(0.75 * cvf);
    const vef1 = interp(T, U, t0 + 1);
    return {
      pfe, t0, tPFE: T[iP] - t0, vbe: interp(T, U, t0), cvf, vef1,
      vef6: interp(T, U, t0 + 6), rel: 100 * vef1 / cvf,
      fef: 0.5 * cvf / Math.max(t75 - t25, 1e-3),
      fef25: fV(0.25 * cvf), fef50: fV(0.5 * cvf), fef75: fV(0.75 * cvf),
      tef: T[n - 1] - t0, dvFinal: cvf - interp(T, U, T[n - 1] - 1), fim
    };
  }

  // Calibra A, β, a cauda c e o volume do envelope para a manobra limpa reproduzir CVF, VEF1 e PFE.
  // Na obstrução grave a curva vira "pico + cauda": usa-se a maior cauda c que ainda alcança a relação pedida.
  function calibrar(alvo, tauR, betaMax = 16) {
    const relAlvo = alvo.vef1 / alvo.cvf;
    if (relAlvo >= 0.6) return calibrarC(alvo, tauR, 0);
    for (const c of [0.2, 0.15, 0.1, 0.07, 0.05, 0.03]) {
      const r = calibrarC(alvo, tauR, c);
      if (Math.abs(r.m.vef1 / r.m.cvf - relAlvo) < 0.004 && r.env.beta <= betaMax) return r;
    }
    return calibrarC(alvo, tauR, 0);
  }
  function calibrarC(alvo, tauR, c) {
    const relAlvo = alvo.vef1 / alvo.cvf;
    const resolver = beta => {
      const env = { A: alvo.pfe * 1.25, beta, c, VCe: alvo.cvf * 1.01 };
      let m;
      for (let k = 0; k < 14; k++) {
        const r = expForcada(env, { tauR });
        m = metricas(r.T, r.U, r.F, r.fim);
        const ea = alvo.pfe / m.pfe, ev = alvo.cvf / m.cvf;
        env.A *= ea; env.VCe *= ev;
        if (Math.abs(ea - 1) < 0.001 && Math.abs(ev - 1) < 0.001) break;
      }
      const r = expForcada(env, { tauR });
      return { env, m: metricas(r.T, r.U, r.F, r.fim) };
    };
    let lo = -0.9, hi = 16;
    const a = resolver(lo);
    if (a.m.vef1 / a.m.cvf <= relAlvo) return a;
    const b = resolver(hi);
    if (b.m.vef1 / b.m.cvf >= relAlvo) return b;
    let best = a;
    for (let it = 0; it < 26; it++) {
      const mid = (lo + hi) / 2, r = resolver(mid);
      best = r;
      const rel = r.m.vef1 / r.m.cvf;
      if (Math.abs(rel - relAlvo) < 0.0005) break;
      if (rel > relAlvo) lo = mid; else hi = mid;
    }
    return best;
  }

  // ---------- Curva prevista (envelope normal calibrado nos valores previstos)
  const cachePrev = new Map();
  function curvaPrevista(pred) {
    const alvo = { cvf: pred.cvf.P, vef1: pred.vef1.P, pfe: pred.pfe.P };
    const chave = [alvo.cvf, alvo.vef1, alvo.pfe].map(x => x.toFixed(3)).join('|');
    let c = cachePrev.get(chave);
    if (!c) {
      const cal = calibrar(alvo, 0.035), r = expForcada(cal.env, { tauR: 0.035 });
      const m = metricas(r.T, r.U, r.F, r.fim), T = [], U = [], F = [];
      for (let i = 0; i < r.T.length; i += 4) { T.push(r.T[i] - m.t0); U.push(r.U[i]); F.push(r.F[i]); }
      c = { T, U, F, m, pif: 0.55 * pred.pfe.P };
      cachePrev.set(chave, c);
    }
    return c;
  }

  // ---------- Paciente (modelo) a partir do caso e dos dados demográficos
  const cacheCal = new Map();
  function paciente(cfg) {
    const C = CASOS[cfg.caso], s = cfg.sev || 0;
    const pred = previstos(cfg.sexo, cfg.idade, cfg.alt, cfg.peso);
    const al = resolve(C.alvo, s), vol = resolve(C.vol, s), fis = resolve(C.fis, s), bd = resolve(C.bd, s);
    const alvo = { cvf: pred.cvf.P * al.cvf, vef1: pred.vef1.P * al.vef1, pfe: pred.pfe.P * al.pfe };
    if (cfg.bd) { alvo.cvf *= bd.cvf; alvo.vef1 *= bd.vef1; alvo.pfe *= bd.pfe; }
    const betaMax = C.betaMax || 16;
    const chave = [alvo.cvf, alvo.vef1, alvo.pfe, betaMax].map(x => x.toFixed(4)).join('|');
    let cal = cacheCal.get(chave);
    if (!cal) { cal = calibrar(alvo, 0.035, betaMax); cacheCal.set(chave, cal); }
    const env = cal.env;
    // volumes absolutos (ilustrativos): VR/CPT cresce com a idade
    const rvFrac = clamp(0.19 + 0.0035 * (cfg.idade - 20), 0.18, 0.4);
    const tlcPrev = pred.cvf.P / (1 - rvFrac);
    const TLC = Math.max(tlcPrev * vol.tlc, env.VCe * 1.18);
    const RV = TLC - env.VCe;
    const VT = vol.vt * (cfg.sexo === 'F' ? 0.9 : 1);
    const FRC = Math.min(RV + vol.frc * env.VCe, TLC - VT - 0.3);
    const erro = C.erro && cfg.variante ? { ...C.erro[cfg.variante] } : {};
    if (erro.esforco) erro.esforco *= pred.pfe.P;
    let cap = null;
    if (C.cap) {
      const c = pick(C.cap, s), v = cfg.variante || 'fixa';
      cap = { e: v === 'extra' ? Infinity : c, i: v === 'intra' ? Infinity : v === 'extra' ? c * 0.75 : c };
    }
    if (cfg.bd) fis.lum = Math.min(1, fis.lum * bd.lum);
    return {
      cfg, pred, alvo, env, calM: cal.m, TLC, RV, FRC, VT, tlcPrev, vol, fis, erro, cap,
      pif: fis.pif * 0.55 * pred.pfe.P
    };
  }

  // Recolhimento elástico (cmH2O) em função do volume absoluto
  function pel(pac, V) {
    const f = clamp((V - pac.RV) / pac.env.VCe, 0, 1.05), k = 2.5;
    return 1 + (pac.fis.pel - 1) * (Math.exp(k * f) - 1) / (Math.exp(k) - 1);
  }

  // ---------- Manobra completa: respiração corrente → inspiração máxima → sopro → inspiração máxima → repouso
  // fases: 0 corrente, 1 inspiração máxima, 2 pausa na CPT, 3 sopro explosivo, 4 expiração sustentada, 5 inspiração forçada, 6 repouso
  function simular(pac, semente) {
    const r = rng(semente), g = () => gauss(r);
    const env = { A: pac.env.A * (1 + 0.03 * g()), beta: pac.env.beta + 0.04 * g(), c: pac.env.c, VCe: pac.env.VCe * (1 + 0.012 * g()) };
    const err = pac.erro || {};
    const tauR = (err.tauR || 0.035) * (1 + 0.1 * g());
    const TLC = pac.TLC, raw = pac.fis.raw;
    const t = [], V = [], F = [], ph = [], ppl = [];
    let tt = 0, v = pac.FRC;
    const push = (f, p, P) => { t.push(tt); V.push(v); F.push(f); ph.push(p); ppl.push(P); tt += DT; };
    const envF = vol => envelope(env, clamp((TLC - vol) / env.VCe, 0, 1));
    const pl = vol => pel(pac, vol);
    const capI = pac.cap ? pac.cap.i : Infinity;
    const vt = pac.VT * (1 + 0.04 * g());

    // respiração corrente (2 ciclos)
    for (let b = 0; b < 2; b++) {
      const nI = Math.round(pac.vol.ti / DT), fi = Math.PI / 2 * vt / pac.vol.ti;
      for (let i = 0; i < nI; i++) { const f = -fi * Math.sin(Math.PI * i / nI); v -= f * DT; push(f, 0, -pl(v) + raw * f); }
      const nE = Math.round(pac.vol.te / DT), fe = Math.PI / 2 * vt / pac.vol.te;
      for (let i = 0; i < nE; i++) { const f = Math.min(fe * Math.sin(Math.PI * i / nE), 0.9 * envF(v)); v -= f * DT; push(f, 0, -pl(v) + raw * f); }
    }
    // inspiração máxima até a CPT (ou abaixo dela, no erro de inspiração incompleta)
    const alvoV = TLC - (err.deficit || 0), dV = alvoV - v;
    let fm = Math.PI / 2 * dV / (1.4 + 0.1 * dV);
    fm = Math.min(fm, capI * 0.95);
    const Tm = Math.PI / 2 * dV / fm, nM = Math.round(Tm / DT);
    for (let i = 0; i < nM; i++) { const f = -fm * Math.sin(Math.PI * i / nM); v -= f * DT; push(f, 1, -pl(v) + raw * f); }
    v = alvoV;
    for (let i = 0; i < Math.round(0.45 / DT); i++) push(0, 2, -pl(v));

    // expiração forçada
    const iSopro = t.length;
    const ex = expForcada(env, { tauR, deficit: err.deficit, capE: pac.cap ? pac.cap.e : 0, esforco: err.esforco, tosses: err.tosses, stopAt: err.stopAt, hesita: err.hesita });
    const Pef = err.esforco ? 40 : 90;
    for (let i = 1; i < ex.T.length; i++) {
      v = alvoV - ex.U[i];
      const fr = clamp((v - pac.RV) / env.VCe, 0, 1);
      const tP = err.hesita ? Math.max(0, ex.T[i] - err.hesita) : ex.T[i];
      const P = (err.hesita && ex.T[i] < err.hesita ? 12 : Pef * (1 - Math.exp(-tP / tauR))) * (0.6 + 0.4 * fr) * (ex.F[i] > 0.02 || ex.fim !== 'interrompida' ? 1 : 0.5);
      push(ex.F[i], ex.T[i] < 0.35 ? 3 : 4, P);
    }
    const iFim = t.length - 1, vFim = v;
    for (let i = 0; i < Math.round(0.25 / DT); i++) push(0, 4, -pl(v) * 0.3);

    // inspiração forçada até a CPT (alça inspiratória)
    const PIF = pac.pif * (1 + 0.04 * g());
    const iIns = t.length;
    for (let i = 1; i < 8 / DT; i++) {
      const y = (v - vFim) / (TLC - vFim);
      if (y >= 0.996) break;
      const yy = 0.06 + 0.94 * y;
      let f = -PIF * (1 - Math.exp(-i * DT / 0.08)) * Math.sqrt(Math.max(0, 1 - (2 * yy - 1) ** 2));
      f = Math.max(f, -capI);
      v = Math.min(v - f * DT, TLC);
      push(f, 5, -pl(v) + raw * f);
    }
    const iInsFim = t.length - 1, vIns = v;
    for (let i = 0; i < Math.round(0.3 / DT); i++) push(0, 6, -pl(v));
    // volta ao repouso
    const dR = v - pac.FRC, TR = 2.4, nR = Math.round(TR / DT), fr0 = Math.PI / 2 * dR / TR;
    for (let i = 0; i < nR; i++) { const f = Math.min(fr0 * Math.sin(Math.PI * i / nR), 0.9 * envF(v)); v -= f * DT; push(f, 6, -pl(v) + raw * f); }
    for (let i = 0; i < Math.round(0.6 / DT); i++) push(0, 6, -pl(v));

    const m = metricas(ex.T, ex.U, ex.F, ex.fim);
    // alça inspiratória
    const fivc = vIns - vFim;
    let pif = 0, fif50 = 0;
    for (let i = iIns; i <= iInsFim; i++) {
      pif = Math.max(pif, -F[i]);
      if (!fif50 && V[i] - vFim >= fivc / 2) fif50 = -F[i];
    }
    return {
      t, V, F, ph, ppl, iSopro, iFim, iIns, iInsFim, m, semente,
      ins: { fivc, pif, fif50 }, tosses: err.tosses || null, env, tauR, TLC, vFim,
      curva: { T: ex.T, U: ex.U, F: ex.F }
    };
  }

  // ---------- Qualidade (ATS/ERS 2019)
  function avaliarManobra(sim) {
    const m = sim.m;
    const c = {
      vbe: m.vbe <= Math.max(0.05 * m.cvf, 0.1),
      tosse: !(sim.tosses && sim.tosses.some(tc => tc - m.t0 >= 0 && tc - m.t0 <= 1)),
      inicio: sim.ins.fivc - m.cvf <= Math.max(0.1, 0.05 * m.cvf),
      fim: m.fim === 'platô' || m.fim === '15 s' || m.tef >= 15,
      continua: m.fim !== 'interrompida'
    };
    const aceitVEF1 = c.vbe && c.tosse && c.inicio;
    return { c, aceitVEF1, utilVEF1: c.vbe && c.tosse, aceitCVF: aceitVEF1 && c.fim && c.continua };
  }

  function grau(vals, nUteis) {
    const v = vals.slice().sort((a, b) => b - a), n = v.length, d = n >= 2 ? v[0] - v[1] : null;
    const g = n >= 3 && d <= 0.15 ? 'A' : n >= 2 && d <= 0.15 ? 'B' : n >= 2 && d <= 0.2 ? 'C' : n >= 2 && d <= 0.25 ? 'D' : n >= 1 ? 'E' : nUteis ? 'U' : 'F';
    return { g, d, n };
  }

  function melhores(sims) {
    if (!sims.length) return null;
    const av = sims.map((s, i) => ({ s, i, q: avaliarManobra(s) }));
    const okF = av.filter(a => a.q.aceitCVF), okV = av.filter(a => a.q.aceitVEF1), uteis = av.filter(a => a.q.utilVEF1);
    const pF = okF.length ? okF : av, pV = okV.length ? okV : uteis.length ? uteis : av;
    const cvf = Math.max(...pF.map(a => a.s.m.cvf)), vef1 = Math.max(...pV.map(a => a.s.m.vef1));
    const pfe = Math.max(...pV.map(a => a.s.m.pfe));
    const melhor = pF.reduce((b, a) => (a.s.m.cvf + a.s.m.vef1 > b.s.m.cvf + b.s.m.vef1 ? a : b));
    const fef50 = melhor.s.m.fef50, fif50 = melhor.s.ins.fif50;
    return {
      cvf, vef1, rel: 100 * vef1 / cvf, pfe, fef: melhor.s.m.fef, tef: melhor.s.m.tef, melhor: melhor.i,
      fef50, fif50, empey: 1000 * vef1 / (pfe * 60), av,
      grauCVF: grau(okF.map(a => a.s.m.cvf), 0), grauVEF1: grau(okV.map(a => a.s.m.vef1), uteis.length),
      confiavel: okF.length > 0 && okV.length > 0
    };
  }

  // ---------- Interpretação (ERS/ATS 2022 + GOLD + GINA)
  const fmt = (x, d = 2) => x.toFixed(d).replace('.', ',');
  function interpretar(pre, pred, pos) {
    const b = pre, z = {
      cvf: escoreZ(pred.cvf, b.cvf), vef1: escoreZ(pred.vef1, b.vef1), rel: escoreZ(pred.rel, b.rel),
      pfe: escoreZ(pred.pfe, b.pfe), fef: escoreZ(pred.fef, b.fef)
    };
    const baixo = { cvf: b.cvf < pred.cvf.lin, vef1: b.vef1 < pred.vef1.lin, rel: b.rel < pred.rel.lin };
    const grav = x => (x >= -2.5 ? 'leve' : x >= -4 ? 'moderado' : 'grave');
    let padrao, frase;
    if (baixo.rel) {
      padrao = 'obstrutivo';
      frase = `Distúrbio ventilatório obstrutivo de grau ${grav(z.vef1)} (VEF1 com escore-z ${fmt(z.vef1, 1)}).`;
      if (baixo.cvf) frase += ' A CVF também está reduzida: pode ser aprisionamento aéreo ou distúrbio misto; só a CPT (pletismografia) diferencia.';
    } else if (baixo.cvf) {
      padrao = 'restritivo';
      frase = `CVF reduzida (escore-z ${fmt(z.cvf, 1)}) com VEF1/CVF preservada: sugere distúrbio ventilatório restritivo, que precisa ser confirmado pela CPT (pletismografia ou diluição de gases). Com CPT normal, o padrão é inespecífico.`;
    } else if (baixo.vef1) {
      padrao = 'prism';
      frase = 'VEF1 reduzido com VEF1/CVF preservada (PRISm, padrão inespecífico): correlacionar com a clínica e com volumes pulmonares.';
    } else {
      padrao = 'normal';
      frase = 'Espirometria dentro dos limites da normalidade.';
    }
    const notas = [];
    if (b.rel < 70 && !baixo.rel) notas.push(`VEF1/CVF de ${fmt(b.rel, 0)}% está abaixo de 70%, mas acima do LIN (${fmt(pred.rel.lin, 0)}%): o critério fixo superestima a obstrução em idosos.`);
    if (b.rel >= 70 && baixo.rel) notas.push(`VEF1/CVF de ${fmt(b.rel, 0)}% está acima de 70%, mas abaixo do LIN (${fmt(pred.rel.lin, 0)}%): em jovens o critério fixo deixaria passar esta obstrução.`);
    if (b.empey > 10) notas.push(`Índice de Empey ${fmt(b.empey, 1)} (VEF1 em mL ÷ PFE em L/min): acima de 10 sugere obstrução de via aérea central, mas também aparece com esforço submáximo. Olhe a forma da alça: há platôs?`);
    if (b.fif50 > 0) {
      const r = b.fef50 / b.fif50;
      if (b.empey > 10 || r > 1.5) notas.push(`FEF50%/FIF50% = ${fmt(r, 2)}: perto de 1 na obstrução fixa, acima de 1 quando só a alça inspiratória achata (extratorácica variável), bem abaixo de 1 quando o platô é só expiratório (intratorácica variável).`);
    }
    if (z.fef < -1.645 && padrao === 'normal') notas.push('FEF25–75% abaixo do LIN isoladamente não define obstrução (ERS/ATS 2022).');
    let bd = null;
    if (pos) {
      const dV = pos.vef1 - b.vef1, dC = pos.cvf - b.cvf;
      const pV = 100 * dV / pred.vef1.P, pC = 100 * dC / pred.cvf.P, pB = 100 * dV / b.vef1;
      bd = { dV, dC, pV, pC, pB, ersats: pV > 10 || pC > 10, gina: pB > 12 && dV > 0.2 };
      if (pos.rel < 70) {
        const p = 100 * pos.vef1 / pred.vef1.P;
        bd.gold = p >= 80 ? 1 : p >= 50 ? 2 : p >= 30 ? 3 : 4;
        bd.goldPct = p;
      }
      bd.relPos = pos.rel;
      bd.obstrPos = pos.rel < pred.rel.lin;
    }
    return { z, baixo, padrao, frase, notas, bd };
  }

  const api = { DT, EQ, CASOS, FAIXA, previstos, escoreZ, paciente, curvaPrevista, simular, pel, metricas, calibrar, expForcada, avaliarManobra, melhores, interpretar, grau, interp, fmt };
  root.Espiro = api;
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
})(typeof self !== 'undefined' ? self : globalThis);
