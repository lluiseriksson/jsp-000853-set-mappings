import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# JSP-000853 (Erdős Problem #1025) — Core Definitions

Canonical definitions for Erdős Problem #1025 (Erdős–Hajnal 1958, Spencer 1972,
Conlon–Fox–Sudakov 2016):
- `IsIndependent f X`: for all distinct `x, y ∈ X`, `f s(x, y) ∉ X`.
- `g n`: the largest `k ≤ n` such that every valid pair mapping `f : Sym2 (Fin n) → Fin n`
  with `f s(x, y) ∉ {x, y}` admits an independent set of size at least `k`.
-/

namespace Erdos1025

/-- `X` is independent (free) for a pair mapping `f` if `f s(x, y) ∉ X` whenever `x ≠ y` are
both in `X`. -/
def IsIndependent {n : ℕ} (f : Sym2 (Fin n) → Fin n) (X : Finset (Fin n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → f s(x, y) ∉ X

/-- `g n` is the largest `k ≤ n` such that every valid pair mapping `f` on `Fin n` with
`f s(x, y) ≠ x` and `f s(x, y) ≠ y` for all `x ≠ y` has an independent set of size at least `k`. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {k : ℕ | k ≤ n ∧ ∀ f : Sym2 (Fin n) → Fin n,
    (∀ x y, x ≠ y → f s(x, y) ≠ x ∧ f s(x, y) ≠ y) →
      ∃ X : Finset (Fin n), IsIndependent f X ∧ k ≤ X.card}

/-- The defining set of `g n` is bounded above by `n`. -/
lemma g_set_bddAbove (n : ℕ) :
    BddAbove {k : ℕ | k ≤ n ∧ ∀ f : Sym2 (Fin n) → Fin n,
      (∀ x y, x ≠ y → f s(x, y) ≠ x ∧ f s(x, y) ≠ y) →
        ∃ X : Finset (Fin n), IsIndependent f X ∧ k ≤ X.card} :=
  ⟨n, fun _ hk => hk.1⟩

/-- Lower bound criterion for `g n`: if `k ≤ n` and every valid pair mapping admits an independent
set of size at least `k`, then `k ≤ g n`. -/
lemma le_g_of_forall {n k : ℕ} (hkn : k ≤ n)
    (h : ∀ f : Sym2 (Fin n) → Fin n,
      (∀ x y, x ≠ y → f s(x, y) ≠ x ∧ f s(x, y) ≠ y) →
        ∃ X : Finset (Fin n), IsIndependent f X ∧ k ≤ X.card) :
    k ≤ g n :=
  le_csSup (g_set_bddAbove n) ⟨hkn, h⟩

/-- Upper bound criterion for `g n`: if there exists a valid pair mapping `f` whose independent sets
all have cardinality at most `M`, then `g n ≤ M`. -/
lemma g_le_of_exists {n M : ℕ}
    (h : ∃ f : Sym2 (Fin n) → Fin n,
      (∀ x y, x ≠ y → f s(x, y) ≠ x ∧ f s(x, y) ≠ y) ∧
      ∀ X : Finset (Fin n), IsIndependent f X → X.card ≤ M) :
    g n ≤ M := by
  obtain ⟨f, hf, hM⟩ := h
  apply csSup_le
  · refine ⟨0, Nat.zero_le n, fun f' _ => ⟨∅, ?_, Nat.zero_le _⟩⟩
    intro x hx
    exact absurd hx (Finset.notMem_empty x)
  · rintro k ⟨_, hk⟩
    obtain ⟨X, hXind, hkX⟩ := hk f hf
    exact hkX.trans (hM X hXind)

end Erdos1025
