import Jsp000853.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# JSP-000853 (Erdős Problem #1025) — Deterministic Grid Upper Bound (Conlon–Fox–Sudakov 2016)

We prove the sharp upper bound `g n ≤ 2 * (Nat.sqrt (n - 1) + 1)` for all `n ≥ 3` (hence
`g n ≤ 3 * √n` for all `n ≥ 4`, and `g n ≤ 4 * √n` for all `n ≥ 3`), following the grid
construction of Conlon, Fox, and Sudakov (2016, *Short proofs of some extremal results II*,
J. Combin. Theory Ser. B, Section 2):

Set `m := Nat.sqrt (n - 1) + 1` so `n ≤ m^2`, and give each `u : Fin n` grid coordinates
`row u = u.val / m < m` and `col u = u.val % m < m`. For any two distinct elements `u, v : Fin n`
with `a = min u v` and `b = max u v`:
- if `row a < row b` and `col a ≠ col b`, map `s(u, v)` to the grid corner `row a * m + col b < b < n`;
- otherwise, map `s(u, v)` to the smallest element of `Fin n \ {u, v}`.

For any independent set `X ⊆ Fin n`, let `M ⊆ X` consist of the maximum-row element in each
occupied column (`|M| ≤ m`). Every remaining element `p ∈ X \ M` has a strictly larger-row element
`p₂ ∈ X` in its column, so `p` must be the unique element of `X` in its row (`|X \ M| ≤ m`).
Hence `|X| ≤ 2 * m`.
-/

namespace Erdos1025

open Finset Real

section GridConstruction

/-- Pick a deterministic element of `Fin n` distinct from `u` and `v` whenever `n ≥ 3`. -/
def avoidTwo {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) : Fin n :=
  if h0 : (⟨0, by omega⟩ : Fin n) ≠ u ∧ (⟨0, by omega⟩ : Fin n) ≠ v then ⟨0, by omega⟩
  else if h1 : (⟨1, by omega⟩ : Fin n) ≠ u ∧ (⟨1, by omega⟩ : Fin n) ≠ v then ⟨1, by omega⟩
  else ⟨2, by omega⟩

lemma avoidTwo_ne {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    avoidTwo hn u v ≠ u ∧ avoidTwo hn u v ≠ v := by
  unfold avoidTwo
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · push Not at h0 h1
    constructor <;> intro h
    · have hu2 : u.val = 2 := by simpa using congrArg Fin.val h.symm
      have h0u : (⟨0, by omega⟩ : Fin n) ≠ u := fun e => by
        have hv := congrArg Fin.val e; dsimp only at hv; omega
      have h1u : (⟨1, by omega⟩ : Fin n) ≠ u := fun e => by
        have hv := congrArg Fin.val e; dsimp only at hv; omega
      have hv0 : v.val = 0 := by simpa using congrArg Fin.val (h0 h0u).symm
      have hv1 : v.val = 1 := by simpa using congrArg Fin.val (h1 h1u).symm
      omega
    · have hv2 : v.val = 2 := by simpa using congrArg Fin.val h.symm
      have h0v : (⟨0, by omega⟩ : Fin n) ≠ v := fun e => by
        have hv := congrArg Fin.val e; dsimp only at hv; omega
      have h1v : (⟨1, by omega⟩ : Fin n) ≠ v := fun e => by
        have hv := congrArg Fin.val e; dsimp only at hv; omega
      have hu0 : u.val = 0 := by
        by_contra hne
        have h0u : (⟨0, by omega⟩ : Fin n) ≠ u := fun e => hne (by simpa using congrArg Fin.val e.symm)
        exact h0v (h0 h0u)
      have hu1 : u.val = 1 := by
        by_contra hne
        have h1u : (⟨1, by omega⟩ : Fin n) ≠ u := fun e => hne (by simpa using congrArg Fin.val e.symm)
        exact h1v (h1 h1u)
      omega

lemma avoidTwo_symm {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    avoidTwo hn u v = avoidTwo hn v u := by
  unfold avoidTwo
  by_cases h0u : (⟨0, by omega⟩ : Fin n) ≠ u <;>
  by_cases h0v : (⟨0, by omega⟩ : Fin n) ≠ v <;>
  by_cases h1u : (⟨1, by omega⟩ : Fin n) ≠ u <;>
  by_cases h1v : (⟨1, by omega⟩ : Fin n) ≠ v <;>
  simp [h0u, h0v, h1u, h1v]

/-- Helper grid corner index when `a.val / m < b.val / m`: `a.val / m * m + b.val % m < b.val`. -/
lemma corner_lt {n m : ℕ} (hm : 0 < m) {a b : Fin n} (hrow : a.val / m < b.val / m) :
    a.val / m * m + b.val % m < n := by
  have hmod : b.val % m < m := Nat.mod_lt b.val hm
  have h1 : a.val / m * m + b.val % m < (a.val / m + 1) * m := by
    have : (a.val / m + 1) * m = a.val / m * m + m := by ring
    omega
  have h2 : (a.val / m + 1) * m ≤ b.val / m * m :=
    Nat.mul_le_mul_right m (Nat.succ_le_of_lt hrow)
  have h3 : b.val / m * m ≤ b.val := by
    have := Nat.div_add_mod b.val m
    have : m * (b.val / m) = b.val / m * m := Nat.mul_comm _ _
    omega
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 (le_trans h2 h3)) (Nat.le_of_lt b.isLt)

/-- Symmetric pair function implementing the Conlon–Fox–Sudakov grid mapping. -/
def cfsPair {n : ℕ} (hn : 3 ≤ n) (m : ℕ) (hm : 0 < m) (u v : Fin n) : Fin n :=
  let a := min u v
  let b := max u v
  if h : a.val / m < b.val / m ∧ a.val % m ≠ b.val % m then
    ⟨a.val / m * m + b.val % m, corner_lt hm h.1⟩
  else
    avoidTwo hn u v

lemma cfsPair_symm {n : ℕ} (hn : 3 ≤ n) (m : ℕ) (hm : 0 < m) (u v : Fin n) :
    cfsPair hn m hm u v = cfsPair hn m hm v u := by
  unfold cfsPair
  simp only [min_comm u v, max_comm u v, avoidTwo_symm hn u v]

/-- The Conlon–Fox–Sudakov set mapping on `Sym2 (Fin n)`. -/
def cfsMap {n : ℕ} (hn : 3 ≤ n) (m : ℕ) (hm : 0 < m) : Sym2 (Fin n) → Fin n :=
  Sym2.lift ⟨cfsPair hn m hm, cfsPair_symm hn m hm⟩

lemma cfsMap_valid {n : ℕ} (hn : 3 ≤ n) (m : ℕ) (hm : 0 < m) :
    ∀ x y : Fin n, x ≠ y → cfsMap hn m hm s(x, y) ≠ x ∧ cfsMap hn m hm s(x, y) ≠ y := by
  intro x y _
  change cfsPair hn m hm x y ≠ x ∧ cfsPair hn m hm x y ≠ y
  unfold cfsPair
  dsimp only
  split_ifs with h
  · set a := min x y
    set b := max x y
    have hval_a : (a.val / m * m + b.val % m) % m = b.val % m := by
      rw [Nat.mul_add_mod_of_lt (Nat.mod_lt b.val hm)]
    have hval_b : (a.val / m * m + b.val % m) / m = a.val / m := by
      rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt b.val hm), add_zero]
    have hne_a : (⟨a.val / m * m + b.val % m, corner_lt hm h.1⟩ : Fin n) ≠ a := by
      intro heq
      have := congrArg (fun z : Fin n => z.val % m) heq
      dsimp only at this
      rw [hval_a] at this
      exact h.2 this.symm
    have hne_b : (⟨a.val / m * m + b.val % m, corner_lt hm h.1⟩ : Fin n) ≠ b := by
      intro heq
      have := congrArg (fun z : Fin n => z.val / m) heq
      dsimp only at this
      rw [hval_b] at this
      exact (Nat.ne_of_lt h.1) this
    rcases le_total x y with hxy | hyx
    · have ha : a = x := min_eq_left hxy
      have hb : b = y := max_eq_right hxy
      exact ⟨fun e => hne_a (e.trans ha.symm), fun e => hne_b (e.trans hb.symm)⟩
    · have ha : a = y := min_eq_right hyx
      have hb : b = x := max_eq_left hyx
      exact ⟨fun e => hne_b (e.trans hb.symm), fun e => hne_a (e.trans ha.symm)⟩
  · exact avoidTwo_ne hn x y

/-- Every independent set of `cfsMap hn m hm` has cardinality at most `2 * m` whenever `n ≤ m^2`. -/
lemma cfsMap_indep_card_le {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m) (hnm : n ≤ m ^ 2)
    {X : Finset (Fin n)} (hX : IsIndependent (cfsMap hn m hm) X) :
    X.card ≤ 2 * m := by
  classical
  -- `M`: elements of `X` achieving the maximum row in their column.
  set M : Finset (Fin n) :=
    X.filter (fun p => ∀ q ∈ X, q.val % m = p.val % m → q.val / m ≤ p.val / m)
  -- `col` is injective on `M`, so `M.card ≤ m`.
  have hM_le : M.card ≤ m := by
    rw [← Finset.card_range m]
    apply Finset.card_le_card_of_injOn (fun p : Fin n => p.val % m)
    · intro p _
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.mod_lt p.val hm
    · intro p₁ hp₁ p₂ hp₂ hcol
      dsimp only at hcol
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hr1 : p₂.val / m ≤ p₁.val / m := hp₁.2 p₂ hp₂.1 hcol.symm
      have hr2 : p₁.val / m ≤ p₂.val / m := hp₂.2 p₁ hp₁.1 hcol
      have hrow : p₁.val / m = p₂.val / m := le_antisymm hr2 hr1
      apply Fin.ext
      have h1 := Nat.div_add_mod p₁.val m
      have h2 := Nat.div_add_mod p₂.val m
      rw [hrow, hcol] at h1
      omega
  -- `row` is injective on `X \ M`, so `(X \ M).card ≤ m`.
  have hXM_le : (X \ M).card ≤ m := by
    rw [← Finset.card_range m]
    apply Finset.card_le_card_of_injOn (fun p : Fin n => p.val / m)
    · intro p _
      rw [Finset.mem_coe, Finset.mem_range]
      have hlt : p.val < m * m := by
        have : m ^ 2 = m * m := sq m
        omega
      exact Nat.div_lt_of_lt_mul hlt
    · intro p₁ hp₁ p₂ hp₂ hrow
      dsimp only at hrow
      rw [Finset.mem_coe, Finset.mem_sdiff] at hp₁ hp₂
      by_contra hne
      -- Since `p₁ ∉ M`, there exists `q ∈ X` in the same column as `p₁` with strictly larger row.
      have hnotM : ¬ ∀ q ∈ X, q.val % m = p₁.val % m → q.val / m ≤ p₁.val / m := by
        intro hall
        exact hp₁.2 (Finset.mem_filter.mpr ⟨hp₁.1, hall⟩)
      push Not at hnotM
      obtain ⟨q, hqX, hqcol, hqrow⟩ := hnotM
      -- Compare `p₂` and `q`: `p₂.val / m = p₁.val / m < q.val / m`, so `p₂ < q`.
      have hrow_p2q : p₂.val / m < q.val / m := hrow.symm ▸ hqrow
      have hcol_p2q : p₂.val % m ≠ q.val % m := by
        intro hceq
        apply hne
        apply Fin.ext
        have h1 := Nat.div_add_mod p₁.val m
        have h2 := Nat.div_add_mod p₂.val m
        rw [hrow, ← hqcol, ← hceq] at h1
        omega
      have hp2_lt_q : p₂ < q := by
        change p₂.val < q.val
        have h1 := Nat.div_add_mod p₂.val m
        have h2 := Nat.div_add_mod q.val m
        have hmod : p₂.val % m < m := Nat.mod_lt p₂.val hm
        have hmul : (p₂.val / m + 1) * m ≤ q.val / m * m :=
          Nat.mul_le_mul_right m (Nat.succ_le_of_lt hrow_p2q)
        have hmul' : m * (p₂.val / m + 1) ≤ m * (q.val / m) := by
          simpa [Nat.mul_comm] using hmul
        have hexp : m * (p₂.val / m + 1) = m * (p₂.val / m) + m := by ring
        omega
      -- Compute `cfsMap hn m hm s(p₂, q) = p₁ ∈ X`, contradicting `hX`!
      have hf_eq : cfsMap hn m hm s(p₂, q) = p₁ := by
        change cfsPair hn m hm p₂ q = p₁
        unfold cfsPair
        have hmin : min p₂ q = p₂ := min_eq_left hp2_lt_q.le
        have hmax : max p₂ q = q := max_eq_right hp2_lt_q.le
        simp only [hmin, hmax]
        rw [dif_pos ⟨hrow_p2q, hcol_p2q⟩]
        apply Fin.ext
        dsimp only
        have h1 := Nat.div_add_mod p₁.val m
        rw [← hrow, hqcol]
        have : p₁.val / m * m = m * (p₁.val / m) := Nat.mul_comm _ _
        omega
      exact hX p₂ hp₂.1 q hqX hp2_lt_q.ne (hf_eq ▸ hp₁.1)
  have hsub : M ⊆ X := Finset.filter_subset _ _
  have hsum : (X \ M).card + M.card = X.card := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- **Conlon–Fox–Sudakov Upper Bound (2016):** For every `n ≥ 4`, `(g n : ℝ) ≤ 3 * √n`. -/
theorem erdos_1025_cfs_upper {n : ℕ} (hn : 4 ≤ n) :
    (g n : ℝ) ≤ 3 * Real.sqrt n := by
  set m : ℕ := Nat.sqrt (n - 1) + 1
  have hm_pos : 0 < m := by omega
  have hnm : n ≤ m ^ 2 := by
    have hlt : n - 1 < m ^ 2 := by
      dsimp only [m]
      have := Nat.lt_succ_sqrt (n - 1)
      simpa [sq] using this
    omega
  have hg_le : g n ≤ 2 * m := by
    apply g_le_of_exists
    exact ⟨cfsMap (by omega) m hm_pos, cfsMap_valid (by omega) m hm_pos,
      fun X hX => cfsMap_indep_card_le (by omega) hm_pos hnm hX⟩
  have hcast : (g n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hg_le
  have hsqrt_le : (Nat.sqrt (n - 1) : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hnat : Nat.sqrt (n - 1) ^ 2 ≤ n := by
      have := Nat.sqrt_le (n - 1)
      rw [sq]
      omega
    exact_mod_cast hnat
  have h2_le_sqrt : (2 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_real : (m : ℝ) = (Nat.sqrt (n - 1) : ℝ) + 1 := by
    dsimp only [m]
    push_cast
    ring
  linarith

end GridConstruction

end Erdos1025
