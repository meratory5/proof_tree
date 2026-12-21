// logic.js — 論理式（命題論理）・読み込み・シーケント計算（G3c）の自動証明
// ブラウザでは window.Logic、node では require('./logic.js') で使う。
'use strict';
(function (root) {

  // ---- 論理式 ----
  // {t:'atom', n, args?} | {t:'bot'} | {t:'not', a} | {t:'and'|'or'|'imp', a, b} | {t:'all'|'ex', v, a}
  // 一階述語論理（2026-12-20 に足した）: 述語は atom に args（項の名前の列）を付けたもの（P x y）。
  // 項は変数・定数の名前だけ（関数記号は無い）。∀ ∃ の v は束縛する変数の名前。
  const Atom = (n, args) => args && args.length ? { t: 'atom', n, args } : { t: 'atom', n };
  const All = (v, a) => ({ t: 'all', v, a });
  const Ex = (v, a) => ({ t: 'ex', v, a });
  const Bot = { t: 'bot' };
  const Not = a => ({ t: 'not', a });
  const And = (a, b) => ({ t: 'and', a, b });
  const Or = (a, b) => ({ t: 'or', a, b });
  const Imp = (a, b) => ({ t: 'imp', a, b });

  // 比べるための文字列（括弧をすべて付ける）
  // 束縛変数の名前の違いは無視する（∀ x, P x と ∀ y, P y は同じ）: 束縛変数を #番号 にする
  function key(f, env = []) {
    if (!Array.isArray(env)) env = []; // arr.map(key) で番号が渡されても大丈夫に
    switch (f.t) {
      case 'atom': return f.args ? f.n + '(' + f.args.map(x => { const i = env.lastIndexOf(x); return i < 0 ? x : '#' + (env.length - 1 - i); }).join(' ') + ')' : f.n;
      case 'bot': return '⊥';
      case 'not': return '¬' + key(f.a, env);
      case 'and': return '(' + key(f.a, env) + '∧' + key(f.b, env) + ')';
      case 'or': return '(' + key(f.a, env) + '∨' + key(f.b, env) + ')';
      case 'imp': return '(' + key(f.a, env) + '→' + key(f.b, env) + ')';
      case 'all': return '∀.' + key(f.a, [...env, f.v]);
      case 'ex': return '∃.' + key(f.a, [...env, f.v]);
    }
  }
  // 自由変数（項の名前）
  function freeVars(f, bound = [], acc = new Set()) {
    switch (f.t) {
      case 'atom': (f.args || []).forEach(x => { if (!bound.includes(x)) acc.add(x); }); break;
      case 'all': case 'ex': freeVars(f.a, [...bound, f.v], acc); break;
      default: if (f.a) freeVars(f.a, bound, acc); if (f.b) freeVars(f.b, bound, acc);
    }
    return acc;
  }
  // 式に出てくる名前すべて（束縛変数も）。新しい変数を選ぶときに避ける
  function allNames(f, acc = new Set()) {
    if (f.t === 'atom') (f.args || []).forEach(x => acc.add(x));
    if (f.v) acc.add(f.v);
    if (f.a) allNames(f.a, acc);
    if (f.b) allNames(f.b, acc);
    return acc;
  }
  // まだ使っていない変数の名前（a b c … a1 b1 …）
  function freshName(used) {
    for (let k = 0; ; k++) for (const c of 'abcdeuvw') { const n = k ? c + k : c; if (!used.has(n)) return n; }
  }
  // f の中の自由な x を t に置き換える（束縛変数が t と重なるときは、束縛変数の名前を変える）
  function subst(f, x, t) {
    switch (f.t) {
      case 'atom': return f.args ? Atom(f.n, f.args.map(y => y === x ? t : y)) : f;
      case 'bot': return f;
      case 'not': return Not(subst(f.a, x, t));
      case 'and': return And(subst(f.a, x, t), subst(f.b, x, t));
      case 'or': return Or(subst(f.a, x, t), subst(f.b, x, t));
      case 'imp': return Imp(subst(f.a, x, t), subst(f.b, x, t));
      case 'all': case 'ex': {
        if (f.v === x || !freeVars(f.a).has(x)) return f;
        let v = f.v, a = f.a;
        if (v === t) { v = freshName(new Set([...allNames(f), t, x])); a = subst(a, f.v, v); }
        return { t: f.t, v, a: subst(a, x, t) };
      }
    }
  }
  // ∀ x, A / ∃ x, A の x に t を入れた式
  const inst = (q, t) => subst(q.a, q.v, t);
  // 一階述語論理の式か（述語の引数か ∀ ∃ がある）
  const isFOL = f => f.t === 'all' || f.t === 'ex' || (f.t === 'atom' && !!f.args) || (!!f.a && isFOL(f.a)) || (!!f.b && isFOL(f.b));
  const eq = (f, g) => key(f) === key(g);

  // 見せるための文字列。Lean 4 と同じ読み方になるように書く:
  //   強さ ¬ > ∧ > ∨ > →、∧ ∨ → はどれも右結合（A ∧ B ∧ C は A ∧ (B ∧ C)）。
  //   見せるときは、結び付きの強さに頼らず括弧を付ける（下の show の中の説明）。
  // full = 括弧を全部付ける（¬p にも付ける）。
  // H = 画面用の飾り {atom(n), op(記号), wrap(中身)}（省くと文字列そのまま）
  const PLAIN = { atom: n => n, op: s => s, wrap: s => s };
  function show(f, full = false, H = PLAIN) {
    // 括弧の付け方（2026-12-22 に決め直した。利用者「∧ が → より優先だから括弧いらないだろ、は傲慢。思いやりをもって」）:
    //   二項の式（∧ ∨ →）や ∀ ∃ が、ほかの式の中に入るときは、結び付きの強さに頼らず、いつも括弧を付ける。
    //   ¬(p ∨ q) → (¬p ∧ ¬q)、p ∧ (q ∧ r)、(∀ x, P x) → (∃ x, P x) のように。
    //   ¬p や p だけは括弧なし。full（括弧を全部付ける）では、¬p にも付ける（(¬p) ∧ (¬q)）。
    //   読み方（優先順位・右結合）は変えていない。括弧を省いて入力しても同じ式として読む
    const bare = g => g.t === 'atom' || g.t === 'bot' || (!full && g.t === 'not');
    const paren = s => '(' + s + ')';
    const sh = g => show(g, full, H);
    const opd = g => bare(g) ? sh(g) : paren(sh(g));
    switch (f.t) {
      case 'atom': return H.wrap(H.atom(f.args ? f.n + ' ' + f.args.join(' ') : f.n));
      // ∀ x, ∃ y, R x y のように量化が続くときは括弧なし
      case 'all': case 'ex': return H.wrap(H.op(f.t === 'all' ? '∀' : '∃') + ' ' + H.atom(f.v) + ', '
        + (f.a.t === 'all' || f.a.t === 'ex' ? sh(f.a) : opd(f.a)));
      case 'bot': return H.wrap(H.op('⊥'));
      // ¬ の中は、¬¬p のように ¬ が続くときと p だけのとき以外、括弧を付ける
      case 'not': return H.wrap(H.op('¬') + (f.a.t === 'atom' || f.a.t === 'bot' || f.a.t === 'not' ? sh(f.a) : paren(sh(f.a))));
      case 'and': case 'or': case 'imp': {
        const op = H.op(f.t === 'and' ? '∧' : f.t === 'or' ? '∨' : '→');
        return H.wrap(opd(f.a) + ' ' + op + ' ' + opd(f.b));
      }
    }
  }

  function subformulas(f, acc = []) {
    acc.push(f);
    if (f.a) subformulas(f.a, acc);
    if (f.b) subformulas(f.b, acc);
    return acc;
  }
  function uniq(fs) {
    const seen = new Set(), out = [];
    for (const f of fs) { const k = key(f); if (!seen.has(k)) { seen.add(k); out.push(f); } }
    return out;
  }

  // ---- 読み込み ----
  const TOKENS = [
    ['<->', 'iff'], ['<=>', 'iff'], ['_|_', 'bot'],
    ['->', 'imp'], ['=>', 'imp'], ['|-', 'turn'], ['/\\', 'and'], ['\\/', 'or'],
    ['&&', 'and'], ['||', 'or'],
    ['↔', 'iff'], ['→', 'imp'], ['⊢', 'turn'], ['∧', 'and'], ['∨', 'or'],
    ['¬', 'not'], ['~', 'not'], ['!', 'not'], ['⊥', 'bot'], ['&', 'and'], ['|', 'or'],
    ['∀', 'all'], ['∃', 'ex'],
    ['(', '('], [')', ')'], [',', ','],
  ];
  function tokenize(s) {
    const out = [];
    let i = 0;
    outer: while (i < s.length) {
      if (/\s/.test(s[i])) { i++; continue; }
      for (const [str, type] of TOKENS) {
        if (s.startsWith(str, i)) { out.push({ type, pos: i }); i += str.length; continue outer; }
      }
      const m = /^[A-Za-z][A-Za-z0-9_']*/.exec(s.slice(i));
      if (m) {
        if (m[0] === 'True') throw new Error('True（⊤）はまだ使えません');
        out.push(m[0] === 'False' ? { type: 'bot', pos: i }
          : m[0] === 'forall' ? { type: 'all', pos: i } : m[0] === 'exists' ? { type: 'ex', pos: i }
          : { type: 'id', v: m[0], pos: i });
        i += m[0].length;
        continue;
      }
      if (s[i] === '\\') {
        const w = /^\\[A-Za-z|\-]*/.exec(s.slice(i))[0];
        throw new Error('「' + w + '」は知らない入力です。\\and \\or \\to \\not \\bot \\iff \\|- \\forall \\exists が使えます');
      }
      throw new Error('「' + s[i] + '」は使えない文字です（' + (i + 1) + ' 文字目）');
    }
    return out;
  }

  function parser(s) {
    const toks = tokenize(s);
    let p = 0;
    const peek = () => toks[p] ? toks[p].type : null;
    const where = () => toks[p] ? '（' + (toks[p].pos + 1) + ' 文字目）' : '（式の終わり）';
    function formula() { return iff(); }
    function iff() {
      const a = imp();
      if (peek() === 'iff') { p++; const b = imp(); return And(Imp(a, b), Imp(b, a)); }
      return a;
    }
    function imp() {
      const a = or();
      if (peek() === 'imp') { p++; return Imp(a, imp()); }
      return a;
    }
    // Lean 4 と同じく、∨ も ∧ も右結合
    function or() {
      const a = and();
      if (peek() === 'or') { p++; return Or(a, or()); }
      return a;
    }
    function and() {
      const a = unary();
      if (peek() === 'and') { p++; return And(a, and()); }
      return a;
    }
    function unary() {
      const t = peek();
      if (t === 'not') { p++; return Not(unary()); }
      if (t === 'bot') { p++; return Bot; }
      if (t === 'id') {
        // P x y（述語に項を並べる）。項は名前だけ
        const n = toks[p++].v, args = [];
        while (peek() === 'id') args.push(toks[p++].v);
        return Atom(n, args);
      }
      if (t === 'all' || t === 'ex') {
        // ∀ x y, A（Lean と同じく、A は右の端まで）
        p++;
        const vs = [];
        while (peek() === 'id') vs.push(toks[p++].v);
        if (!vs.length) throw new Error((t === 'all' ? '∀' : '∃') + ' のあとに変数の名前が要ります' + where());
        if (peek() !== ',') throw new Error('変数の名前のあとに「,」が要ります（∀ x, P x のように）' + where());
        p++;
        let body = formula();
        for (let j = vs.length - 1; j >= 0; j--) body = { t, v: vs[j], a: body };
        return body;
      }
      if (t === '(') {
        p++;
        const f = formula();
        if (peek() !== ')') throw new Error('「)」が足りません' + where());
        p++;
        return f;
      }
      throw new Error('ここには式が来るはずです' + where());
    }
    function list() {
      const fs = [];
      if (peek() === null || peek() === 'turn') return fs;
      fs.push(formula());
      while (peek() === ',') { p++; fs.push(formula()); }
      return fs;
    }
    return {
      formula() {
        if (!toks.length) throw new Error('式が空です');
        const f = formula();
        if (p < toks.length) throw new Error('余分なものがあります' + where());
        return f;
      },
      sequent() {
        if (!toks.length) throw new Error('式が空です');
        const left = list();
        if (peek() === 'turn') {
          p++;
          const right = list();
          if (p < toks.length) throw new Error('余分なものがあります' + where());
          return { L: left, R: right };
        }
        if (p < toks.length) throw new Error('余分なものがあります' + where());
        if (left.length !== 1) throw new Error('式がいくつもあるときは、⊢（|-）で前提と結論を分けてください');
        return { L: [], R: left };
      },
    };
  }
  // VS Code の Lean 拡張と同じ入力: \and のあとに空白などを打つと ∧ に変わる
  const ABBREV = {
    and: '∧', wedge: '∧', land: '∧', or: '∨', vee: '∨', lor: '∨',
    to: '→', r: '→', imp: '→', rightarrow: '→',
    not: '¬', neg: '¬', lnot: '¬', bot: '⊥', false: '⊥',
    iff: '↔', lr: '↔', leftrightarrow: '↔', '|-': '⊢', vdash: '⊢', entails: '⊢',
    forall: '∀', all: '∀', fa: '∀', exists: '∃', ex: '∃'
  };
  // final = 文の終わりにある \and なども変える（入力を確定したとき）
  function expandAbbrev(s, final) {
    const re = final ? /\\(\|-|[A-Za-z]+)/g : /\\(\|-|[A-Za-z]+)(?=[^A-Za-z])/g;
    return s.replace(re, (m, w) => ABBREV[w] || ABBREV[w.toLowerCase()] || m);
  }

  const parseFormula = s => parser(expandAbbrev(s, true)).formula();
  const parseSequent = s => parser(expandAbbrev(s, true)).sequent();

  // ---- シーケント計算 G3c（構造規則のいらない LK） ----
  // 左右の i 番目の式に規則を当てて、上に来るシーケントの組を返す。原子式・⊥ なら null。
  // ∀R ∃L は、まだ使っていない変数（固有変数）を自分で選ぶ。∀L ∃R は項 t が要る（t が無ければ
  // {rule, needTerm: true} を返す）。∀L ∃R は元の式を残す（何度でも、別の項で使えるように）。
  const seqNames = (Ls, Rs) => { const u = new Set(); [...Ls, ...Rs].forEach(f => allNames(f, u)); return u; };
  // avoid = 固有変数として避けたい名前（自動証明は、枝でこれまでに出た名前をすべて渡す）
  function decompose(Ls, Rs, side, i, t, avoid) {
    const f = (side === 'L' ? Ls : Rs)[i];
    const rep = (arr, ...ins) => [...arr.slice(0, i), ...ins, ...arr.slice(i + 1)];
    if (f.t === 'all' || f.t === 'ex') {
      const r = (f.t === 'all') === (side === 'R') ? null : (f.t === 'all' ? '∀L' : '∃R');
      if (!r) { // ∀R / ∃L
        const a = freshName(avoid ? new Set([...avoid, ...seqNames(Ls, Rs)]) : seqNames(Ls, Rs));
        return side === 'R'
          ? { rule: '∀R', eigen: a, kids: [[Ls, rep(Rs, inst(f, a))]] }
          : { rule: '∃L', eigen: a, kids: [[rep(Ls, inst(f, a)), Rs]] };
      }
      if (t == null) return { rule: r, needTerm: true, kids: null };
      return side === 'L'
        ? { rule: r, term: t, kids: [[[...Ls, inst(f, t)], Rs]] }
        : { rule: r, term: t, kids: [[Ls, [...Rs, inst(f, t)]]] };
    }
    if (side === 'L') {
      switch (f.t) {
        case 'and': return { rule: '∧L', kids: [[rep(Ls, f.a, f.b), Rs]] };
        case 'or': return { rule: '∨L', kids: [[rep(Ls, f.a), Rs], [rep(Ls, f.b), Rs]] };
        case 'imp': return { rule: '→L', kids: [[rep(Ls), [...Rs, f.a]], [rep(Ls, f.b), Rs]] };
        case 'not': return { rule: '¬L', kids: [[rep(Ls), [...Rs, f.a]]] };
      }
    } else {
      switch (f.t) {
        case 'and': return { rule: '∧R', kids: [[Ls, rep(Rs, f.a)], [Ls, rep(Rs, f.b)]] };
        case 'or': return { rule: '∨R', kids: [[Ls, rep(Rs, f.a, f.b)]] };
        case 'imp': return { rule: '→R', kids: [[[...Ls, f.a], rep(Rs, f.b)]] };
        case 'not': return { rule: '¬R', kids: [[[...Ls, f.a], rep(Rs)]] };
      }
    }
    return null;
  }

  // 上に何も要らずに閉じられるか: 'Ax'（左右に同じ式）/ '⊥L'（左に ⊥）/ null
  function canAx(Ls, Rs) { return Ls.some(f => Rs.some(g => eq(f, g))); }
  function canBotL(Ls) { return Ls.some(f => f.t === 'bot'); }
  function closeRule(Ls, Rs) {
    if (canAx(Ls, Rs)) return 'Ax';
    if (canBotL(Ls)) return '⊥L';
    return null;
  }

  const LIMIT = 20000;
  // 一階述語論理で、1 本の枝で ∀L ∃R を使ってよい回数（これを超えたら「探しきれなかった」葉にする）
  const Q_LIMIT = 12;
  // 自動で証明木を作る。G3c の規則はどれも可逆なので、どの順に当てても
  // 「証明できるなら必ず見つかる」。分かれない規則を先に使う。
  // 一階述語論理: ∀R ∃L（固有変数）は命題の規則と同じく先に使う。それでも閉じなければ、
  // ∀L ∃R を、いま出てくる項（無ければ新しい変数 1 つ）で、まだ入れていない組み合わせから 1 つずつ使う。
  // 入れる組み合わせが尽きて閉じなければ、その葉が反例（定義域 = 出てくる項）。回数の上限で止めた葉は cut。
  // 返す木: {L, R, rule, prin:{side,i}, kids, fail, cut?}。fail = 閉じられなかった葉。
  function auto(Ls, Rs, budget = { n: 0 }, qn = 0, used = new Set(), seen = new Set()) {
    if (++budget.n > LIMIT) throw new Error('式が大きすぎて、自動では探しきれません');
    // この枝でこれまでに出た名前（固有変数は、これと重ならないものにする。自然演繹に直すときに要る）
    seen = new Set([...seen, ...seqNames(Ls, Rs)]);
    const c = closeRule(Ls, Rs);
    if (c) return { L: Ls, R: Rs, rule: c, kids: [] };
    let best = null;
    search:
    for (const side of ['L', 'R']) {
      const arr = side === 'L' ? Ls : Rs;
      for (let i = 0; i < arr.length; i++) {
        const f = arr[i];
        if ((side === 'L' && f.t === 'all') || (side === 'R' && f.t === 'ex')) continue;
        const d = decompose(Ls, Rs, side, i, undefined, seen);
        if (!d) continue;
        if (d.kids.length === 1) { best = { side, i, d }; break search; }
        if (!best) best = { side, i, d };
      }
    }
    if (best) {
      return {
        L: Ls, R: Rs, rule: best.d.rule, prin: { side: best.side, i: best.i }, eigen: best.d.eigen,
        kids: best.d.kids.map(([l, r]) => auto(l, r, budget, qn, used, seen)),
      };
    }
    // ∀L ∃R
    const qs = [];
    Ls.forEach((f, i) => { if (f.t === 'all') qs.push(['L', i, f]); });
    Rs.forEach((f, i) => { if (f.t === 'ex') qs.push(['R', i, f]); });
    if (!qs.length) return { L: Ls, R: Rs, rule: null, kids: [], fail: true };
    const fv = new Set();
    [...Ls, ...Rs].forEach(f => freeVars(f, [], fv));
    const terms = fv.size ? [...fv].sort() : [freshName(seen)];
    for (const t of terms) {
      for (const [side, i, f] of qs) {
        // 同じ式に同じ項を入れるのは、この枝で 1 回だけ（入れた式が →L などで消えても、もう一度は入れない）
        const u = side + key(f) + '@' + t;
        if (used.has(u)) continue;
        if (qn >= Q_LIMIT) return { L: Ls, R: Rs, rule: null, kids: [], fail: true, cut: true };
        const d = decompose(Ls, Rs, side, i, t);
        return {
          L: Ls, R: Rs, rule: d.rule, prin: { side, i }, term: t,
          kids: d.kids.map(([l, r]) => auto(l, r, budget, qn + 1, new Set([...used, u]), seen)),
        };
      }
    }
    return { L: Ls, R: Rs, rule: null, kids: [], fail: true };
  }

  function findFail(t) {
    if (t.fail) return t;
    for (const k of t.kids) { const f = findFail(k); if (f) return f; }
    return null;
  }

  // 閉じられなかった葉から反例（どの原子式を真・偽にすれば式が成り立たないか）を作る
  // 一階述語論理では、定義域 dom（葉に出てくる項）も付ける。左にない原子式は偽にする
  function counterModel(leaf) {
    const nm = f => show(f);
    const T = uniq(leaf.L.filter(f => f.t === 'atom')).map(nm);
    const F = uniq(leaf.R.filter(f => f.t === 'atom')).map(nm);
    const fol = [...leaf.L, ...leaf.R].some(isFOL);
    if (!fol) return { T, F };
    const fv = new Set();
    [...leaf.L, ...leaf.R].forEach(f => freeVars(f, [], fv));
    return { T, F, dom: fv.size ? [...fv].sort() : ['a'], cut: !!leaf.cut };
  }
  function counterText(cm) {
    if (cm.cut) return '（探す回数の上限で止めたので、反例かどうか分からない）';
    const parts = [...cm.T.map(n => n + ' = 真'), ...cm.F.map(n => n + ' = 偽')];
    if (cm.dom) return '定義域 {' + cm.dom.join(', ') + '} で、' + (cm.T.length ? cm.T.join(', ') + ' だけが真' : 'どの原子式も偽')
      + (cm.F.length ? '（' + cm.F.join(', ') + ' は偽）' : '');
    return parts.length ? parts.join(', ') : '（原子式をどう決めても）';
  }

  // 古典論理で Γ ⊢ Δ が証明できるか。{ok, cm}
  // 一階述語論理で、探す回数の上限で止まったときは {ok: true, unknown: true}（分からない。間違いとは言わない）
  function provable(Ls, Rs) {
    const t = auto(Ls, Rs);
    const f = findFail(t);
    if (f && f.cut) return { ok: true, unknown: true };
    return f ? { ok: false, cm: counterModel(f) } : { ok: true };
  }

  // ---- 自然演繹の自動証明 ----
  // 直観主義のシーケント計算 G4ip（Dyckhoff。ループせずに必ず止まる）で探し、探しながら
  // 自然演繹の木を組み立てる。直観主義で証明できず、古典論理で証明できるときは、
  // 根で RAA（¬G を仮定して ⊥）を使う。Glivenko の定理（命題論理では Γ ⊢古典 G ⇔ Γ ⊢直観 ¬¬G）
  // により、そのときは Γ, ¬G ⊢ ⊥ が直観主義で必ず証明できる。
  //
  // 導出 d = {rule, f（結論）, kids:[d], v?（hyp の葉の仮定）, vars?（この段で外す仮定）}
  // 仮定 v = {id, f}
  // rule は app.js の自然演繹と同じ名前: hyp →I →E ∧I ∧E ∨I左 ∨I右 ∨E ¬I ¬E ⊥E RAA
  const ND_LIMIT = 200000;
  let vid = 0;
  const mkVar = f => ({ id: ++vid, f });
  const hypD = v => ({ rule: 'hyp', f: v.f, kids: [], v });
  // ¬A は A → ⊥ と同じに扱う（木には ¬I・¬E として出す）
  const asImp = f => f.t === 'imp' ? f : f.t === 'not' ? { a: f.a, b: Bot } : null;
  const mkImp = (a, b) => b.t === 'bot' ? Not(a) : Imp(a, b);
  const appD = (dF, dX) => dF.f.t === 'not'
    ? { rule: '¬E', f: Bot, kids: [dF, dX] }
    : { rule: '→E', f: dF.f.b, kids: [dF, dX] };
  const lamD = (target, v, body) => ({ rule: target.t === 'not' ? '¬I' : '→I', f: target, kids: [body], vars: [v] });
  const botE = (d, g) => g.t === 'bot' ? d : { rule: '⊥E', f: g, kids: [d] };

  // ctx = [{f, d}]（d は、そこまでの仮定から f を導く導出）
  function ndSearch(ctx, g, S) {
    if (++S.n > (S.limit || ND_LIMIT)) throw new Error('式が大きすぎて、自動では探しきれません');
    const k = [...new Set(ctx.map(c => key(c.f)))].sort().join(',') + '⊢' + key(g);
    if (S.failed.has(k)) return null;
    // 同じ問いを探している途中でまた出てきたら、そこは打ち切る（下の「つなぐ」で輪になるのを防ぐ）。
    // 打ち切りがあった探索の失敗は、ほかの道では成功しうるので覚えない。
    if (S.active.has(k)) { S.cut++; return null; }
    S.active.add(k);
    const cut0 = S.cut;
    let r;
    try { r = ndSearch1(ctx, g, S); } finally { S.active.delete(k); }
    if (!r && S.cut === cut0) S.failed.add(k);
    return r;
  }
  const newS = () => ({ n: 0, failed: new Set(), active: new Set(), cut: 0, qd: 0, classical: false });
  // 一階述語論理: 1 本の道で、選び方で結果が変わる量化子の規則（∀E ∃I）を使ってよい回数
  const ND_Q_LIMIT = 6;
  const ctxNames = (ctx, g) => { const u = new Set(); ctx.forEach(c => allNames(c.f, u)); allNames(g, u); return u; };
  // 項の候補: いま出てくる自由変数（無ければ新しい変数 1 つ）
  function termsOf(ctx, g) {
    const fv = new Set();
    ctx.forEach(c => freeVars(c.f, [], fv));
    freeVars(g, [], fv);
    return fv.size ? [...fv].sort() : [freshName(ctxNames(ctx, g))];
  }
  // 量化子の規則を 1 段深く使って探す（回数の上限を超えたら打ち切る）
  function qStep(S, fn) {
    if (S.qd >= ND_Q_LIMIT) { S.cut++; return null; }
    S.qd++;
    try { return fn(); } finally { S.qd--; }
  }
  function ndSearch1(ctx, g, S) {
    // 1. 閉じる
    for (const c of ctx) if (eq(c.f, g)) return c.d;
    for (const c of ctx) if (c.f.t === 'bot') return botE(c.d, g);
    // 2. 目標の側の、いつ使ってもよい規則（→I ¬I ∧I）
    const gi = (g.t === 'imp' || g.t === 'not') ? asImp(g) : null;
    if (gi) {
      // 同じ式がもう仮定にあれば、仮定を増やさない（増やし続けて止まらなくなるのを防ぐ）
      const v = mkVar(gi.a);
      const ctx2 = ctx.some(x => eq(x.f, gi.a)) ? ctx : [...ctx, { f: gi.a, d: hypD(v) }];
      const body = ndSearch(ctx2, gi.b, S);
      return body ? lamD(g, v, body) : null;
    }
    if (g.t === 'and') {
      const d1 = ndSearch(ctx, g.a, S);
      if (!d1) return null;
      const d2 = ndSearch(ctx, g.b, S);
      return d2 ? { rule: '∧I', f: g, kids: [d1, d2] } : null;
    }
    if (g.t === 'all') { // ∀I: まだどこにも出てこない変数 a で、A(a) を示す
      const a = freshName(ctxNames(ctx, g));
      const body = ndSearch(ctx, inst(g, a), S);
      return body ? { rule: '∀I', f: g, kids: [body], eigen: a } : null;
    }
    // 2.5 後ろ向きにつなぐ: 仮定に A1 → … → An → g があれば、A1 … An を示して →E。
    // 人が書く証明に近い形になる（2026-12-20 に足した。これが無いと ((p ∧ q) → r) → p → q → r が
    // G4ip の書き換えを通って遠回りになっていた）。失敗しても下の G4ip に進むので、見つかる式は減らない。
    // 一階述語論理: ∀ x, … の x には、目標と合う項を入れてみる（∀E。すぐ下の chain）
    for (const c of ctx) {
      const r = chain(ctx, g, c.f, c.d, [], S, 0);
      if (r) return r;
    }
    // 3. 仮定の側の、いつ使ってもよい規則
    for (let i = 0; i < ctx.length; i++) {
      const c = ctx[i], f = c.f, rest = [...ctx.slice(0, i), ...ctx.slice(i + 1)];
      // ほかの仮定から分かってしまう仮定は、もう使わない。
      // 画面の木では、∨E で場合分けしたあとも X ∨ Y が仮定に残るので、これをしないと
      // ヒントが同じ場合分けを何度でも勧めてしまう（2026-12-20 に利用者が見つけた）。
      const has = x => rest.some(r => eq(r.f, x));
      if ((f.t === 'or' && (has(f.a) || has(f.b)))
        || (f.t === 'and' && has(f.a) && has(f.b))
        || (f.t === 'imp' && has(f.b))
        || has(f)) {
        return ndSearch(rest, g, S);
      }
      if (f.t === 'and') {
        return ndSearch([...rest,
          { f: f.a, d: { rule: '∧E', f: f.a, kids: [c.d] } },
          { f: f.b, d: { rule: '∧E', f: f.b, kids: [c.d] } }], g, S);
      }
      if (f.t === 'ex') { // ∃E: まだどこにも出てこない変数 a で、A(a) を仮定する
        const a = freshName(ctxNames(ctx, g));
        const v = mkVar(inst(f, a));
        const d1 = ndSearch([...rest, { f: v.f, d: hypD(v) }], g, S);
        return d1 ? { rule: '∃E', f: g, kids: [c.d, d1], vars: [v], eigen: a } : null;
      }
      if (f.t === 'or') {
        const va = mkVar(f.a), vb = mkVar(f.b);
        const d1 = ndSearch([...rest, { f: f.a, d: hypD(va) }], g, S);
        if (!d1) return null;
        const d2 = ndSearch([...rest, { f: f.b, d: hypD(vb) }], g, S);
        return d2 ? { rule: '∨E', f: g, kids: [c.d, d1, d2], vars: [va, vb] } : null;
      }
      const im = asImp(f);
      if (!im) continue;
      const A = im.a, B = im.b;
      if (A.t === 'bot') return ndSearch(rest, g, S); // ⊥ → B は役に立たない
      if (A.t === 'atom') {
        const pa = ctx.find(x => eq(x.f, A));
        if (pa) return ndSearch([...rest, { f: B, d: appD(c.d, pa.d) }], g, S);
        continue;
      }
      if (A.t === 'and') { // (C ∧ D) → B を C → (D → B) に
        const DB = mkImp(A.b, B), CDB = mkImp(A.a, DB);
        const vc = mkVar(A.a), vd = mkVar(A.b);
        const d = lamD(CDB, vc, lamD(DB, vd, appD(c.d, { rule: '∧I', f: A, kids: [hypD(vc), hypD(vd)] })));
        return ndSearch([...rest, { f: CDB, d }], g, S);
      }
      if (A.t === 'or') { // (C ∨ D) → B を C → B と D → B に
        const CB = mkImp(A.a, B), DB = mkImp(A.b, B);
        const vc = mkVar(A.a), vd = mkVar(A.b);
        const d1 = lamD(CB, vc, appD(c.d, { rule: '∨I左', f: A, kids: [hypD(vc)] }));
        const d2 = lamD(DB, vd, appD(c.d, { rule: '∨I右', f: A, kids: [hypD(vd)] }));
        return ndSearch([...rest, { f: CB, d: d1 }, { f: DB, d: d2 }], g, S);
      }
    }
    // 4. 選び方で結果が変わる規則（だめなら次を試す）
    if (g.t === 'or') {
      let d = ndSearch(ctx, g.a, S);
      if (d) return { rule: '∨I左', f: g, kids: [d] };
      d = ndSearch(ctx, g.b, S);
      if (d) return { rule: '∨I右', f: g, kids: [d] };
    }
    // 一階述語論理: ∀E（仮定の ∀ x, A に項を入れて、仮定に足す。∀ の式は残す）と ∃I
    for (const c of ctx) {
      if (c.f.t !== 'all') continue;
      for (const t of termsOf(ctx, g)) {
        const x = inst(c.f, t);
        if (ctx.some(y => eq(y.f, x))) continue;
        const r = qStep(S, () => ndSearch([...ctx, { f: x, d: { rule: '∀E', f: x, kids: [c.d], term: t } }], g, S));
        if (r) return r;
      }
    }
    if (g.t === 'ex') {
      for (const t of termsOf(ctx, g)) {
        const r = qStep(S, () => ndSearch(ctx, inst(g, t), S));
        if (r) return { rule: '∃I', f: g, kids: [r], term: t };
      }
    }
    // 仮定 (∀ x, A) → B や (∃ x, A) → B: 前を示せれば B が使える
    for (let i = 0; i < ctx.length; i++) {
      const c = ctx[i], im = asImp(c.f);
      if (!im || !(im.a.t === 'all' || im.a.t === 'ex')) continue;
      const rest = [...ctx.slice(0, i), ...ctx.slice(i + 1)];
      const p1 = ndSearch(rest, im.a, S);
      if (!p1) continue;
      const r = ndSearch([...rest, { f: im.b, d: appD(c.d, p1) }], g, S);
      if (r) return r;
    }
    for (let i = 0; i < ctx.length; i++) {
      const c = ctx[i], im = asImp(c.f);
      if (!im || !(im.a.t === 'imp' || im.a.t === 'not')) continue;
      // (C → D) → B: 「D → B があるとして C → D」と「B があるとして目標」
      const A = im.a, B = im.b, ai = asImp(A), rest = [...ctx.slice(0, i), ...ctx.slice(i + 1)];
      const DB = mkImp(ai.b, B), vd = mkVar(ai.b), vc = mkVar(ai.a);
      const dDB = lamD(DB, vd, appD(c.d, lamD(A, vc, hypD(vd))));
      const p1 = ndSearch([...rest, { f: DB, d: dDB }], A, S);
      if (!p1) continue;
      const r = ndSearch([...rest, { f: B, d: appD(c.d, p1) }], g, S);
      if (r) return r;
    }
    return null;
  }

  // ---- 短い証明を探す（2026-12-22） ----
  // 利用者「¬(p ∧ q) → (¬p ∨ ¬q) の証明図は流石に長すぎる。もっと短くできる」を受けて足した。
  // 上の探索（G4ip の書き換え＋いちばん下で RAA、一階述語論理ではシーケント計算からの書き直し）は
  // 必ず見つかるが、遠回りの木になりやすい（¬(p ∧ q) → (¬p ∨ ¬q) で 73 段）。
  // ここでは、人が教科書で書く形（目標を分ける・仮定を使う・示せない所で背理法）だけを使い、
  // 段の数（木の節の数）を 1 つずつ増やしながら探す。見つかった最初の木が、この探し方の中でいちばん小さい。
  // 決まった回数で見つからなければ諦め、上の探索の木をそのまま使う。
  const SHORT_STEPS = 400000;
  const dsize = d => 1 + (d.kids || []).reduce((a, k) => a + dsize(k), 0);
  function ndShort(ctx0, goal, maxSize, classical) {
    const S = { n: 0 };
    let eid = 0;
    const entry = (f, d) => ({ f, d, id: ++eid });
    const ctx1 = ctx0.map(c => entry(c.f, c.d));
    const memo = new Map();   // 鍵 → {fail: その大きさまでは無い, proof}
    const ckey = (ctx, g) => ctx.map(c => c.id).join(',') + '⊢' + key(g);
    const tick = () => { if (++S.n > SHORT_STEPS) throw new Error('short: limit'); };

    // ctx の仮定から、大きさ b 以下で g を示す、いちばん小さい木（無ければ null）
    function prove(ctx, g, b) {
      if (b < 1) return null;
      const k = ckey(ctx, g);
      let m = memo.get(k);
      if (!m) { m = { fail: 0, proof: null }; memo.set(k, m); }
      if (m.proof) return dsize(m.proof) <= b ? m.proof : null;
      for (let s = m.fail + 1; s <= b; s++) {
        const r = exact(ctx, g, s);
        if (r) { m.proof = r; return r; }
        m.fail = s;
      }
      return null;
    }
    // ちょうど大きさ s 以下で（それより小さいのは無いと分かっている前提で）探す
    function exact(ctx, g, s) {
      tick();
      for (const c of ctx) if (eq(c.f, g) && dsize(c.d) <= s) return c.d;
      if (s < 2) return null;
      // 目標を分ける
      const gi = (g.t === 'imp' || g.t === 'not') ? asImp(g) : null;
      if (gi) {
        const v = mkVar(gi.a);
        const body = prove([...ctx, entry(gi.a, hypD(v))], gi.b, s - 1);
        if (body) return lamD(g, v, body);
      }
      if (g.t === 'and') {
        const r = two(ctx, g.a, ctx, g.b, s - 1);
        if (r) return { rule: '∧I', f: g, kids: r };
      }
      if (g.t === 'all') {
        const a = freshName(ctxNames(ctx, g));
        const body = prove(ctx, inst(g, a), s - 1);
        if (body) return { rule: '∀I', f: g, kids: [body], eigen: a };
      }
      if (g.t === 'or') {
        let d = prove(ctx, g.a, s - 1);
        if (d) return { rule: '∨I左', f: g, kids: [d] };
        d = prove(ctx, g.b, s - 1);
        if (d) return { rule: '∨I右', f: g, kids: [d] };
      }
      if (g.t === 'ex') {
        for (const t of termsOf(ctx, g)) {
          const d = prove(ctx, inst(g, t), s - 1);
          if (d) return { rule: '∃I', f: g, kids: [d], term: t };
        }
      }
      // 仮定を使う（→E ¬E ∧E ∀E を重ねて、目標の形にする）
      for (const c of ctx) {
        const r = use(ctx, c.f, c.d, g, s);
        if (r) return r;
      }
      // 仮定で場合分け（∨E）・名前を付ける（∃E）
      for (let i = 0; i < ctx.length; i++) {
        const c = ctx[i];
        if (c.spent) continue;
        const rest = ctx.map((x, j) => j === i ? Object.assign({}, x, { spent: true }) : x);
        if (c.f.t === 'or' && !ctx.some(x => eq(x.f, c.f.a) || eq(x.f, c.f.b))) {
          const va = mkVar(c.f.a), vb = mkVar(c.f.b);
          const r = two([...rest, entry(c.f.a, hypD(va))], g, [...rest, entry(c.f.b, hypD(vb))], g, s - 1 - dsize(c.d));
          if (r) return { rule: '∨E', f: g, kids: [c.d, ...r], vars: [va, vb] };
        }
        if (c.f.t === 'ex') {
          const a = freshName(ctxNames(ctx, g));
          const v = mkVar(inst(c.f, a));
          const d1 = prove([...rest, entry(v.f, hypD(v))], g, s - 1 - dsize(c.d));
          if (d1) return { rule: '∃E', f: g, kids: [c.d, d1], vars: [v], eigen: a };
        }
      }
      // 背理法: 示したいことの否定を仮定して、矛盾を出す
      if (classical && g.t !== 'bot' && !(g.t === 'imp' || g.t === 'not' || g.t === 'and' || g.t === 'all')
        && !ctx.some(x => x.f.t === 'not' && eq(x.f.a, g))) {
        const v = mkVar(Not(g));
        const d = prove([...ctx, entry(v.f, hypD(v))], Bot, s - 1);
        if (d) return { rule: 'RAA', f: g, kids: [d], vars: [v] };
      }
      return null;
    }
    // 2 つの目標を、合わせて大きさ b 以下で（1 つめをいちばん小さく取り、残りを 2 つめに）
    function two(c1, g1, c2, g2, b) {
      const d1 = prove(c1, g1, b - 1);
      if (!d1) return null;
      const d2 = prove(c2, g2, b - dsize(d1));
      return d2 ? [d1, d2] : null;
    }
    // 仮定（またはそこから出した式）f（導出 d）を、除去の規則で g の形まで持っていく。全体の大きさ s 以下
    function use(ctx, f, d, g, s) {
      const sz = dsize(d);
      if (sz > s) return null;
      if (eq(f, g)) return d;
      if (f.t === 'bot') return sz + 1 <= s ? botE(d, g) : null;
      if (f.t === 'and') {
        return use(ctx, f.a, { rule: '∧E', f: f.a, kids: [d] }, g, s)
          || use(ctx, f.b, { rule: '∧E', f: f.b, kids: [d] }, g, s);
      }
      const im = asImp(f);
      if (im) {
        // 前（A）を示して、後ろ（B、¬A なら ⊥）を使う。後ろを使う分の大きさが少なくとも 1 要る
        if (!couldReach(im.b, g)) return null;
        const pa = prove(ctx, im.a, s - sz - 1);
        if (!pa) return null;
        return use(ctx, im.b, appD(d, pa), g, s);
      }
      if (f.t === 'all') {
        for (const t of termsOf(ctx, g)) {
          const x = inst(f, t);
          const r = use(ctx, x, { rule: '∀E', f: x, kids: [d], term: t }, g, s);
          if (r) return r;
        }
      }
      return null;
    }
    // f を除去の規則で崩していって、g（または ⊥ から ⊥E で g）に届きうるか（届かない道を早く捨てる）
    function couldReach(f, g) {
      if (eq(f, g) || f.t === 'bot') return true;
      if (f.t === 'and') return couldReach(f.a, g) || couldReach(f.b, g);
      const im = asImp(f);
      if (im) return couldReach(im.b, g);
      if (f.t === 'all') return true; // 中に入れるもの次第なので、ここでは捨てない
      return false;
    }
    try {
      return prove(ctx1, goal, maxSize);
    } catch (e) {
      return null;
    }
  }

  // ---- シーケント計算 G3c の証明を、自然演繹（古典）に直す ----
  // Γ ⊢ Δ の証明から、Γ と ¬Δ を仮定して ⊥ を導く。EL[key(A)] = A の導出、ER[key(A)] = ¬A の導出。
  function seqToND(t, ctx, goal) {
    const EL = new Map(ctx.map(c => [key(c.f), c.d]));
    if (goal.t === 'bot') return tr(t, EL, new Map([[key(Bot), notBot()]]));
    const v = mkVar(Not(goal));
    return { rule: 'RAA', f: goal, kids: [tr(t, EL, new Map([[key(goal), hypD(v)]]))], vars: [v] };
  }
  function notBot() { const v = mkVar(Bot); return { rule: '¬I', f: Not(Bot), kids: [hypD(v)], vars: [v] }; }
  const plus = (M, f, d) => new Map([...M, [key(f), d]]);
  // ¬A を仮定して kid から ⊥ を出し、RAA で A を得る
  function raa(A, kid, EL, ER) {
    if (A.t === 'bot') return tr(kid, EL, plus(ER, Bot, notBot()));
    const v = mkVar(Not(A));
    return { rule: 'RAA', f: A, kids: [tr(kid, EL, plus(ER, A, hypD(v)))], vars: [v] };
  }
  // ¬A の導出: A を仮定して、それを使う導出 mk(A の導出) から ⊥
  function notI(A, mk) { const v = mkVar(A); return { rule: '¬I', f: Not(A), kids: [mk(hypD(v))], vars: [v] }; }
  function tr(n, EL, ER) {
    const k = n.kids;
    if (n.rule === 'Ax') {
      const A = n.L.find(f => n.R.some(g => eq(f, g)));
      return appD(ER.get(key(A)), EL.get(key(A)));
    }
    if (n.rule === '⊥L') return EL.get(key(Bot));
    const side = n.prin.side, f = (side === 'L' ? n.L : n.R)[n.prin.i];
    if (side === 'L') {
      const d = EL.get(key(f));
      switch (n.rule) {
        case '∧L': return tr(k[0], plus(plus(EL, f.a, { rule: '∧E', f: f.a, kids: [d] }), f.b, { rule: '∧E', f: f.b, kids: [d] }), ER);
        case '∨L': {
          const va = mkVar(f.a), vb = mkVar(f.b);
          return { rule: '∨E', f: Bot, kids: [d, tr(k[0], plus(EL, f.a, hypD(va)), ER), tr(k[1], plus(EL, f.b, hypD(vb)), ER)], vars: [va, vb] };
        }
        case '→L': { const dA = raa(f.a, k[0], EL, ER); return tr(k[1], plus(EL, f.b, appD(d, dA)), ER); }
        case '¬L': return appD(d, raa(f.a, k[0], EL, ER));
        case '∃L': {
          const x = inst(f, n.eigen), v = mkVar(x);
          return { rule: '∃E', f: Bot, kids: [d, tr(k[0], plus(EL, x, hypD(v)), ER)], vars: [v], eigen: n.eigen };
        }
        case '∀L': { const x = inst(f, n.term); return tr(k[0], plus(EL, x, { rule: '∀E', f: x, kids: [d], term: n.term }), ER); }
      }
    } else {
      const dn = ER.get(key(f));
      switch (n.rule) {
        case '∧R': return appD(dn, { rule: '∧I', f, kids: [raa(f.a, k[0], EL, ER), raa(f.b, k[1], EL, ER)] });
        case '∨R': {
          const nA = notI(f.a, h => appD(dn, { rule: '∨I左', f, kids: [h] }));
          const nB = notI(f.b, h => appD(dn, { rule: '∨I右', f, kids: [h] }));
          return tr(k[0], EL, plus(plus(ER, f.a, nA), f.b, nB));
        }
        case '→R': {
          // ¬B: B なら A → B（A は使わずに外す）
          const nB = notI(f.b, h => appD(dn, lamD(f, mkVar(f.a), h)));
          // A: ¬A なら A → B（A と ¬A から ⊥、⊥E で B）なので矛盾
          const vna = mkVar(Not(f.a)), va = mkVar(f.a);
          const dA = { rule: 'RAA', f: f.a, vars: [vna], kids: [appD(dn, lamD(f, va, botE(appD(hypD(vna), hypD(va)), f.b)))] };
          return tr(k[0], plus(EL, f.a, dA), plus(ER, f.b, nB));
        }
        case '¬R': {
          const v = mkVar(Not(f.a));
          const dA = { rule: 'RAA', f: f.a, vars: [v], kids: [appD(dn, hypD(v))] };
          return tr(k[0], plus(EL, f.a, dA), ER);
        }
        case '∀R': {
          const x = inst(f, n.eigen);
          return appD(dn, { rule: '∀I', f, kids: [raa(x, k[0], EL, ER)], eigen: n.eigen });
        }
        case '∃R': {
          const x = inst(f, n.term);
          return tr(k[0], EL, plus(ER, x, notI(x, h => appD(dn, { rule: '∃I', f, kids: [h], term: n.term }))));
        }
      }
    }
    throw new Error('自然演繹に直せない規則: ' + n.rule);
  }

  // 仮定 f（導出 d）を、→ と ∀ をたどって目標 g まで伸ばす。ants = 途中で要る前の式
  function chain(ctx, g, f, d, ants, S, depth) {
    if (eq(f, g)) {
      if (!ants.length) return null; // 仮定そのもの（1. で閉じている）
      const ds = [];
      for (const a of ants) {
        if (a.term != null) continue;
        const x = ndSearch(ctx, a.f, S);
        if (!x) return null;
        ds.push(x);
      }
      return rebuild(d, ants, ds);
    }
    if (depth > 6) return null;
    const im = asImp(f);
    if (im) return chain(ctx, g, im.b, d, [...ants, { f: im.a, at: depth }], S, depth + 1);
    if (f.t === 'all') {
      for (const t of termsOf(ctx, g)) {
        const r = chain(ctx, g, inst(f, t), d, [...ants, { term: t, f: null, at: depth, q: f }], S, depth + 1);
        if (r) return r;
      }
    }
    return null;
  }
  // chain で集めた手順（→E と ∀E）を、元の仮定 d から順に当てる
  function rebuild(d, steps, ds) {
    let cur = d, j = 0;
    for (const st of steps) {
      if (st.term != null) {
        const x = inst(cur.f, st.term);
        cur = { rule: '∀E', f: x, kids: [cur], term: st.term };
      } else {
        cur = appD(cur, ds[j++]);
      }
    }
    return cur;
  }

  // 前提 premises から goal の自然演繹の証明を作る。
  // 返り値 {proof, premVars（premises と同じ順の仮定）, classical（RAA を使ったか）} / 証明できなければ null
  // 古典論理のとき: →I・¬I・∧I は先に使い（古典論理でも可逆）、直観主義で示せない目標でだけ RAA を使う。
  // こうすると ¬¬p → p は「→I のあと、p を RAA で」という、教科書どおりの形になる。
  function ndClassical(ctx, g, S) {
    const d = ndSearch(ctx, g, S);
    if (d) return d;
    const gi = (g.t === 'imp' || g.t === 'not') ? asImp(g) : null;
    if (gi) {
      const v = mkVar(gi.a);
      const body = ndClassical([...ctx, { f: gi.a, d: hypD(v) }], gi.b, S);
      return body ? lamD(g, v, body) : null;
    }
    if (g.t === 'and') {
      const d1 = ndClassical(ctx, g.a, S), d2 = d1 && ndClassical(ctx, g.b, S);
      return d2 ? { rule: '∧I', f: g, kids: [d1, d2] } : null;
    }
    if (g.t === 'bot') return null; // Γ ⊢ ⊥ は、古典で言えれば直観主義でも言える
    const v = mkVar(Not(g));
    const d2 = ndSearch([...ctx, { f: v.f, d: hypD(v) }], Bot, S);
    return d2 ? { rule: 'RAA', f: g, kids: [d2], vars: [v] } : null;
  }

  // opts.intuitionistic = 直観主義論理だけで探す（RAA を使わない。示せなければ null）
  function ndProve(premises, goal, opts = {}) {
    const premVars = premises.map(mkVar);
    const ctx = premVars.map(v => ({ f: v.f, d: hypD(v) }));
    // 古典論理の木は、短い証明が見つかればそちらにする（ndShort）
    const shorter = d => { const r = ndShort(ctx, goal, dsize(d) - 1, true); return r || d; };
    const S = newS();
    const fol = [...premises, goal].some(isFOL);
    let d = null;
    if (fol) {
      // 一階述語論理: 直観主義の探索は完全ではないので、回数を絞って探し、見つからなければ下へ
      S.limit = 20000;
      try { d = ndSearch(ctx, goal, S); } catch (e) { S.cut++; }
      if (opts.stats) Object.assign(opts.stats, { cut: S.cut > 0 });
    } else d = ndSearch(ctx, goal, S);
    if (d) return { proof: d, premVars, classical: false };
    if (opts.intuitionistic) return null;
    if (!provable(premises, [goal]).ok) return null;
    if (fol) {
      // 一階述語論理では Glivenko の定理が成り立たない。シーケント計算 G3c の証明を、規則ごとに
      // 自然演繹に直す（seqToND）。木は大きくなるが、G3c で見つかれば必ず作れる
      const t = auto(premises, [goal]);
      if (findFail(t)) return null;
      const long = seqToND(t, ctx, goal);
      return { proof: shorter(long), premVars, classical: true };
    }
    const d2 = ndClassical(ctx, goal, S);
    if (!d2) return null; // Glivenko の定理から、ここには来ないはず
    return { proof: shorter(d2), premVars, classical: true };
  }

  // 直観主義論理で Γ ⊢ G が言えるか（G4ip は直観主義の命題論理で完全なので、見つからなければ言えない）
  // 一階述語論理では、見つからなかったときに「証明できない」と言い切れないので null（分からない）を返すことがある
  function provableI(premises, goal) {
    const st = {};
    if (ndProve(premises, goal, { intuitionistic: true, stats: st }) !== null) return true;
    if (![...premises, goal].some(isFOL)) return false;
    const pr = provable(premises, [goal]);
    return pr.ok && !pr.unknown ? null : false;
  }

  // 有限のモデルで一階述語論理の式の真偽を出す。M = {dom: [名前], T: Set（真の原子式を show した文字列）}
  // env = 束縛変数 → 定義域の名前
  function evalFO(f, M, env = {}) {
    switch (f.t) {
      case 'atom': return M.T.has(show(f.args ? Atom(f.n, f.args.map(x => env[x] || x)) : f));
      case 'bot': return false;
      case 'not': return !evalFO(f.a, M, env);
      case 'and': return evalFO(f.a, M, env) && evalFO(f.b, M, env);
      case 'or': return evalFO(f.a, M, env) || evalFO(f.b, M, env);
      case 'imp': return !evalFO(f.a, M, env) || evalFO(f.b, M, env);
      case 'all': return M.dom.every(e => evalFO(f.a, M, { ...env, [f.v]: e }));
      case 'ex': return M.dom.some(e => evalFO(f.a, M, { ...env, [f.v]: e }));
    }
  }

  // ---- 真理値表 ----
  // T = 真にする原子式の名前の Set
  function evalF(f, T) {
    switch (f.t) {
      case 'atom': return T.has(f.n);
      case 'bot': return false;
      case 'not': return !evalF(f.a, T);
      case 'and': return evalF(f.a, T) && evalF(f.b, T);
      case 'or': return evalF(f.a, T) || evalF(f.b, T);
      case 'imp': return !evalF(f.a, T) || evalF(f.b, T);
    }
  }
  // Γ ⊢ Δ の真理値表。cols = 原子式のあとに、複合した部分式を小さい順（前提と結論を含む）。
  // rows[i] = {T, vals（cols と同じ順の真偽）, counter（前提が全部真で結論が全部偽＝反例）}
  function truthTable(Ls, Rs, maxAtoms = 6) {
    const atoms = [...new Set([...Ls, ...Rs].flatMap(f => [...atomsOf(f)]))].sort();
    if (atoms.length > maxAtoms) return { tooMany: true, atoms };
    const size = f => 1 + (f.a ? size(f.a) : 0) + (f.b ? size(f.b) : 0);
    const comp = uniq([...Ls, ...Rs].flatMap(f => subformulas(f)).filter(f => f.t !== 'atom'))
      .sort((x, y) => size(x) - size(y));
    const cols = [...atoms.map(Atom), ...comp];
    const rows = [];
    for (let m = 0; m < (1 << atoms.length); m++) {
      // 上の行ほど真が多い並び（教科書の並べ方）
      const T = new Set(atoms.filter((a, i) => !(m >> (atoms.length - 1 - i) & 1)));
      rows.push({
        T, vals: cols.map(c => evalF(c, T)),
        counter: Ls.every(f => evalF(f, T)) && Rs.every(f => !evalF(f, T)),
      });
    }
    return { atoms, cols, rows };
  }

  // ---- Lean 4 に書き出す ----
  // 自然演繹の木（画面の形: {goal, rule, kids, hyp:{label,f}, dis}）を Lean 4 の証明の項にする。
  // カリー・ハワード対応: →I = fun、→E = 関数の適用、∧I = ⟨_, _⟩、∧E = .1 / .2、∨I = Or.inl / Or.inr、
  // ∨E = Or.elim、¬I = fun（¬A は A → False）、¬E = 適用、⊥E = False.elim、RAA = Classical.byContradiction。
  // まだ示していない目標は sorry。premHyps = 前提の仮定（木の葉の hyp と同じもの）
  // 一階述語論理の束縛変数には型 α を書く（∀ x : α, …）。書かないと、使わない変数の型が決まらない
  function leanF(f) {
    return show(f).replace(/⊥/g, 'False').replace(/([∀∃]) ([A-Za-z][A-Za-z0-9_']*), /g, '$1 $2 : α, ');
  }
  function atomsOf(f, acc = new Set()) {
    if (f.t === 'atom') acc.add(f.n);
    if (f.a) atomsOf(f.a, acc);
    if (f.b) atomsOf(f.b, acc);
    return acc;
  }
  // 述語の名前と引数の数
  function predsOf(f, acc = new Map()) {
    if (f.t === 'atom') acc.set(f.n, Math.max(acc.get(f.n) || 0, (f.args || []).length));
    if (f.a) predsOf(f.a, acc);
    if (f.b) predsOf(f.b, acc);
    return acc;
  }
  function toLean(tree, premHyps, name = 'proof_tree_example') {
    const atoms = new Set();
    (function walk(n) {
      atomsOf(n.goal, atoms);
      if (n.hyp) atomsOf(n.hyp.f, atoms);
      n.kids.forEach(walk);
    })(tree);
    premHyps.forEach(h => atomsOf(h.f, atoms));
    const preds = new Map();
    let fol = false;
    (function walk(n) {
      predsOf(n.goal, preds); if (n.hyp) predsOf(n.hyp.f, preds);
      if (isFOL(n.goal) || n.eigen != null || n.term != null) fol = true;
      n.kids.forEach(walk);
    })(tree);
    premHyps.forEach(h => { predsOf(h.f, preds); if (isFOL(h.f)) fol = true; });
    // 項の名前のうち、固有変数として fun で束縛されていないもの = 定理の引数 (a : α)
    const params = new Set();
    (function walk(n, bound) {
      const add = f => freeVars(f).forEach(x => { if (!bound.has(x)) params.add(x); });
      add(n.goal);
      if (n.hyp) add(n.hyp.f);
      if (n.term != null && !bound.has(n.term)) params.add(n.term);
      n.kids.forEach((k, i) => {
        const inner = (n.rule === '∀I' || (n.rule === '∃E' && i === 1)) ? new Set([...bound, n.eigen]) : bound;
        walk(k, inner);
      });
    })(tree, new Set());
    premHyps.forEach(h => freeVars(h.f).forEach(x => params.add(x)));
    const names = new Set([...atoms, ...params]);
    (function walk(n) { if (n.eigen != null) names.add(n.eigen); n.kids.forEach(walk); })(tree);
    const hb = [...names].some(a => /^h/.test(a)) ? 'hh' : 'h';
    const premName = new Map(premHyps.map((h, i) => [h, hb + 'p' + (i + 1)]));
    const hname = h => h.label == null ? (premName.get(h) || premName.get(premHyps.find(x => eq(x.f, h.f)))) : hb + h.label;
    const typed = (t, f, n) => n.rule === 'hyp' ? t : '(' + t + ' : ' + leanF(f) + ')';
    // 使わない仮定（空の仮定外し）は _ を付ける（Lean の「使っていない変数」の注意を出さない）
    const used = new Set();
    (function walk(n) { if (n.rule === 'hyp' && n.hyp.label != null) used.add(n.hyp.label); n.kids.forEach(walk); })(tree);
    const bn = lb => (used.has(Number(lb)) ? '' : '_') + hb + lb;
    function term(n) {
      const k = n.kids, t = i => term(k[i]);
      switch (n.rule) {
        case null: case undefined: return 'sorry';
        case 'hyp': return hname(n.hyp);
        case '→I': case '¬I': return '(fun (' + bn(n.dis) + ' : ' + leanF(n.goal.a) + ') => ' + t(0) + ')';
        case 'RAA': return '(Classical.byContradiction (fun (' + bn(n.dis) + ' : ' + leanF(Not(n.goal)) + ') => ' + t(0) + '))';
        case '→E': case '¬E': return '(' + typed(t(0), k[0].goal, k[0]) + ' ' + t(1) + ')';
        case '∧I': return '⟨' + t(0) + ', ' + t(1) + '⟩';
        case '∧E': return typed(t(0), k[0].goal, k[0]) + (eq(n.goal, k[0].goal.a) ? '.1' : '.2');
        case '∨I左': return '(Or.inl ' + t(0) + ')';
        case '∨I右': return '(Or.inr ' + t(0) + ')';
        case '∨E': {
          const [a, b] = String(n.dis).split(','), m = k[0].goal;
          return '(Or.elim ' + typed(t(0), m, k[0]) + ' (fun (' + bn(a) + ' : ' + leanF(m.a) + ') => ' + t(1)
            + ') (fun (' + bn(b) + ' : ' + leanF(m.b) + ') => ' + t(2) + '))';
        }
        case '⊥E': return '(False.elim ' + t(0) + ')';
        case '∀I': return '(fun (' + n.eigen + ' : α) => ' + t(0) + ')';
        case '∀E': return '(' + typed(t(0), k[0].goal, k[0]) + ' ' + n.term + ')';
        case '∃I': return '(Exists.intro ' + n.term + ' ' + t(0) + ' : ' + leanF(n.goal) + ')';
        case '∃E': return '(Exists.elim ' + typed(t(0), k[0].goal, k[0]) + ' (fun (' + n.eigen + ' : α) (' + bn(n.dis) + ' : '
          + leanF(inst(k[0].goal, n.eigen)) + ') => ' + t(1) + '))';
      }
      throw new Error('Lean に書き出せない規則: ' + n.rule);
    }
    let binders;
    if (!fol) binders = atoms.size ? '{' + [...atoms].join(' ') + ' : Prop} ' : '';
    else {
      // 一階述語論理: 定義域の型 α、述語 P : α → Prop、自由な項 (a : α)
      const byType = new Map();
      [...preds].forEach(([n, ar]) => {
        const ty = ar ? 'α → '.repeat(ar) + 'Prop' : 'Prop';
        byType.set(ty, [...(byType.get(ty) || []), n]);
      });
      binders = '{α : Type} ' + [...byType].map(([ty, ns]) => '{' + ns.join(' ') + ' : ' + ty + '} ').join('')
        + (params.size ? '(' + [...params].sort().join(' ') + ' : α) ' : '');
    }
    const prem = premHyps.map((h, i) => '(' + hb + 'p' + (i + 1) + ' : ' + leanF(h.f) + ') ').join('');
    return 'theorem ' + name + ' ' + binders + prem + ':\n    ' + leanF(tree.goal) + ' :=\n  ' + term(tree) + '\n';
  }

  // logic.js の自動証明の導出を、画面と同じ形の木にする（テストと Lean の確かめに使う）
  function derToTree(r) {
    let next = 1;
    const premHyps = r.premVars.map(v => ({ label: null, f: v.f }));
    const conv = (d, scope) => {
      const n = { goal: d.f, rule: d.rule, kids: [], hyp: null, dis: null };
      if (d.rule === 'hyp') { n.hyp = scope.get(d.v.id); return n; }
      const bind = v => { const h = { label: next++, f: v.f }; return [h, new Map(scope).set(v.id, h)]; };
      if (d.eigen != null) n.eigen = d.eigen;
      if (d.term != null) n.term = d.term;
      if (d.rule === '∃E') {
        const [h, sc] = bind(d.vars[0]); n.dis = h.label;
        n.kids = [conv(d.kids[0], scope), conv(d.kids[1], sc)];
      } else if (d.rule === '→I' || d.rule === '¬I' || d.rule === 'RAA') {
        const [h, sc] = bind(d.vars[0]); n.dis = h.label; n.kids = [conv(d.kids[0], sc)];
      } else if (d.rule === '∨E') {
        const [ha, sa] = bind(d.vars[0]), [hb, sb] = bind(d.vars[1]);
        n.dis = ha.label + ',' + hb.label;
        n.kids = [conv(d.kids[0], scope), conv(d.kids[1], sa), conv(d.kids[2], sb)];
      } else n.kids = d.kids.map(k => conv(k, scope));
      return n;
    };
    return { tree: conv(r.proof, new Map(r.premVars.map((v, i) => [v.id, premHyps[i]]))), premHyps };
  }

  const api = {
    Atom, Bot, Not, And, Or, Imp, key, eq, show, subformulas, uniq,
    tokenize, parseFormula, parseSequent, expandAbbrev, ABBREV,
    decompose, canAx, canBotL, closeRule, auto, findFail, counterModel, counterText, provable,
    ndProve, toLean, derToTree, leanF, provableI, evalFO, seqToND, All, Ex, freeVars, subst, inst, freshName, isFOL, allNames, evalF, truthTable,
  };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.Logic = api;
})(this);
