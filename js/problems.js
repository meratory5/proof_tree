// problems.js — 問題集。level ごとに並べる。kind: 'i' = 直観主義でも証明できる / 'c' = 古典論理でだけ / 'x' = 証明できない
// tests/test_logic.js が、kind が本当にそのとおりかを確かめる。
'use strict';
(function (root) {
  const PROBLEMS = [
    { level: '入門', items: [
      ['p → p', 'i'], ['(p ∧ q) → p', 'i'], ['p → (p ∨ q)', 'i'], ['(p ∧ q) → (q ∧ p)', 'i'],
      ['p → q, p ⊢ q', 'i'], ['p → (q → p)', 'i'], ['(p ∨ q) → (q ∨ p)', 'i'],
    ] },
    { level: '基本', items: [
      ['(p → q) → ((q → r) → (p → r))', 'i'], ['(p → (q → r)) → ((p ∧ q) → r)', 'i'], ['((p ∧ q) → r) → (p → (q → r))', 'i'],
      ['p → ¬¬p', 'i'], ['(p → q) → (¬q → ¬p)', 'i'], ['⊥ → p', 'i'], ['p ∨ q, ¬p ⊢ q', 'i'],
      ['(p ∧ (q ∨ r)) → ((p ∧ q) ∨ (p ∧ r))', 'i'], ['((p ∧ q) ∨ (p ∧ r)) → (p ∧ (q ∨ r))', 'i'],
    ] },
    { level: 'ド・モルガンなど', items: [
      ['¬(p ∨ q) → (¬p ∧ ¬q)', 'i'], ['(¬p ∧ ¬q) → ¬(p ∨ q)', 'i'], ['(¬p ∨ ¬q) → ¬(p ∧ q)', 'i'],
      ['((p ∨ q) → r) → ((p → r) ∧ (q → r))', 'i'], ['(p ↔ q) → (q ↔ p)', 'i'], ['¬¬¬p → ¬p', 'i'], ['¬¬(p ∨ ¬p)', 'i'],
    ] },
    { level: '古典論理（RAA が要る）', items: [
      ['¬¬p → p', 'c'], ['p ∨ ¬p', 'c'], ['((p → q) → p) → p', 'c'], ['¬(p ∧ q) → (¬p ∨ ¬q)', 'c'],
      ['(¬q → ¬p) → (p → q)', 'c'], ['(p → q) → (¬p ∨ q)', 'c'], ['(p → q) ∨ (q → p)', 'c'],
    ] },
    { level: '一階述語論理（∀ ∃）', items: [
      ['∀ x, P x ⊢ P a', 'i'], ['(∀ x, (P x → Q x)) → ((∀ x, P x) → (∀ x, Q x))', 'i'],
      ['((∀ x, P x) ∧ (∀ x, Q x)) → (∀ x, (P x ∧ Q x))', 'i'], ['(∃ x, (P x ∧ Q x)) → ((∃ x, P x) ∧ (∃ x, Q x))', 'i'],
      ['¬(∃ x, P x) → (∀ x, ¬P x)', 'i'], ['(∃ x, ¬P x) → ¬(∀ x, P x)', 'i'], ['(∃ x, ∀ y, R x y) → (∀ y, ∃ x, R x y)', 'i'],
      ['¬(∀ x, P x) → (∃ x, ¬P x)', 'c'], ['∃ x, (P x → (∀ y, P y))', 'c'],
    ] },
    { level: '証明できない（反例を探す。シーケント計算で）', items: [
      ['(p → q) → (q → p)', 'x'], ['(p ∨ q) → p', 'x'], ['¬(p ∧ q) → (¬p ∧ ¬q)', 'x'], ['(p → q) → ((p → r) → (q → r))', 'x'],
      ['(∃ x, P x) → (∀ x, P x)', 'x'], ['(∀ x, (P x ∨ Q x)) → ((∀ x, P x) ∨ (∀ x, Q x))', 'x'],
    ] },
  ];
  if (typeof module !== 'undefined' && module.exports) module.exports = PROBLEMS;
  else root.PROBLEMS = PROBLEMS;
})(this);
