import Jsp000853.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# JSP-000853 (Erdős Problem #1025) — Probabilistic Lower Bound (Spencer 1972)

We prove Spencer's (1972) lower bound `g n ≥ (1 / 2) * √n` for all `n ≥ 1` using an elementary,
`MeasureTheory`-free finite probability distribution on `Finset (Fin n)` with deletion:
1. Weight `probWeight U p S = p^|S| * (1-p)^(|U|-|S|)` sums to `1` over `U.powerset`.
2. For any `T ⊆ U`, `∑_{T ⊆ S ⊆ U} probWeight U p S = p^|T|`.
3. By linearity of expectation on `|S| - |badPairs f S|`, setting `p = (√(2 n))⁻¹` yields a subset
   `S ⊆ Fin n` whose altered independent subset `X = S \ (badPairs f S).image f` satisfies
   `|X| ≥ n p - C(n, 2) p^3 ≥ (3 / (4 √2)) √n ≥ (1 / 2) √n`.
-/

namespace Erdos1025

open Finset Real

section FiniteProductWeight

variable {α : Type*} [DecidableEq α]

/-- Exact binomial product probability weight on `U.powerset`. -/
def probWeight (U : Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

omit [DecidableEq α] in
lemma probWeight_nonneg {U S : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ probWeight U p S := by
  unfold probWeight
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

/-- The binomial product weights over all subsets of `U` sum to `1`. -/
lemma sum_probWeight_powerset (U : Finset α) (p : ℝ) :
    ∑ S ∈ U.powerset, probWeight U p S = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [probWeight]
  | @insert a U ha ih =>
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS hSimg
      rw [mem_powerset] at hS
      rw [mem_image] at hSimg
      obtain ⟨B, _, rfl⟩ := hSimg
      exact ha (hS (mem_insert_self a B))
    have hpow : (insert a U).powerset = U.powerset ∪ U.powerset.image (insert a) := by
      ext S
      simp only [mem_powerset, mem_union, mem_image]
      constructor
      · intro hS
        by_cases haS : a ∈ S
        · right
          refine ⟨S.erase a, ?_, Finset.insert_erase haS⟩
          intro x hx
          have hne : x ≠ a := (Finset.mem_erase.mp hx).1
          exact (Finset.mem_insert.mp (hS (Finset.mem_erase.mp hx).2)).resolve_left hne
        · left
          intro x hx
          rcases Finset.mem_insert.mp (hS hx) with rfl | hxU
          · exact absurd hx haS
          · exact hxU
      · rintro (hS | ⟨B, hB, rfl⟩)
        · exact hS.trans (Finset.subset_insert a U)
        · exact Finset.insert_subset_insert a hB
    rw [hpow, Finset.sum_union hdisj]
    have h1 : ∑ S ∈ U.powerset, probWeight (insert a U) p S =
        (1 - p) * ∑ S ∈ U.powerset, probWeight U p S := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [mem_powerset] at hS
      unfold probWeight
      rw [Finset.card_insert_of_notMem ha, Nat.succ_sub (Finset.card_le_card hS), pow_succ]
      ring
    have hinj : Set.InjOn (insert a) (U.powerset : Set (Finset α)) := by
      intro B₁ hB₁ B₂ hB₂ heq
      rw [mem_coe, mem_powerset] at hB₁ hB₂
      have ha1 : a ∉ B₁ := fun h => ha (hB₁ h)
      have ha2 : a ∉ B₂ := fun h => ha (hB₂ h)
      have := congrArg (fun S => S.erase a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    have h2 : ∑ S ∈ U.powerset.image (insert a), probWeight (insert a U) p S =
        p * ∑ B ∈ U.powerset, probWeight U p B := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      rw [mem_powerset] at hB
      have haB : a ∉ B := fun h => ha (hB h)
      unfold probWeight
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
          Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

/-- The total weight of subsets `S ⊆ U` containing a fixed subset `T ⊆ U` is `p ^ T.card`. -/
lemma sum_probWeight_contains {U T : Finset α} (hTU : T ⊆ U) (p : ℝ) :
    ∑ S ∈ U.powerset.filter (fun S => T ⊆ S), probWeight U p S = p ^ T.card := by
  have hbij : ∑ S ∈ U.powerset.filter (fun S => T ⊆ S), probWeight U p S =
      p ^ T.card * ∑ B ∈ (U \ T).powerset, probWeight (U \ T) p B := by
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_nbij (fun B => T ∪ B)
    · intro B hB
      rw [mem_powerset] at hB
      rw [mem_filter, mem_powerset]
      exact ⟨Finset.union_subset hTU (hB.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      rw [mem_coe, mem_powerset] at hB₁ hB₂
      have hdisj1 : Disjoint T B₁ := Disjoint.mono_right hB₁ Finset.disjoint_sdiff
      have hdisj2 : Disjoint T B₂ := Disjoint.mono_right hB₂ Finset.disjoint_sdiff
      have := congrArg (· \ T) heq
      simpa [Finset.union_sdiff_cancel_left hdisj1, Finset.union_sdiff_cancel_left hdisj2] using this
    · intro S hS
      rw [mem_coe, mem_filter, mem_powerset] at hS
      refine ⟨S \ T, ?_, Finset.union_sdiff_of_subset hS.2⟩
      rw [mem_coe, mem_powerset]
      exact Finset.sdiff_subset_sdiff hS.1 Subset.rfl
    · intro B hB
      rw [mem_powerset] at hB
      have hdisj : Disjoint T B := Disjoint.mono_right hB Finset.disjoint_sdiff
      have hleU : T.card ≤ U.card := Finset.card_le_card hTU
      have hleB : B.card ≤ (U \ T).card := Finset.card_le_card hB
      unfold probWeight
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hTU]
      have hsub : U.card - (T.card + B.card) = U.card - T.card - B.card := by omega
      rw [hsub, pow_add]
      ring
  rw [hbij, sum_probWeight_powerset, mul_one]

/-- First-moment existence lemma: if a real-valued function `F` on `U.powerset` has expectation
at least `M`, then some `S ∈ U.powerset` satisfies `M ≤ F S`. -/
lemma exists_ge_of_expectation {U : Finset α} {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset α → ℝ) (hE : M ≤ ∑ S ∈ U.powerset, probWeight U p S * F S) :
    ∃ S ∈ U.powerset, M ≤ F S := by
  by_contra hall
  push Not at hall
  have hstrict : ∑ S ∈ U.powerset, probWeight U p S * F S <
      ∑ S ∈ U.powerset, probWeight U p S * M := by
    apply Finset.sum_lt_sum
    · intro S hS
      exact mul_le_mul_of_nonneg_left (hall S hS).le (probWeight_nonneg hp0 hp1)
    · have hne : (U.powerset.filter (fun S => 0 < probWeight U p S)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : ∑ S ∈ U.powerset, probWeight U p S = 0 := by
          apply Finset.sum_eq_zero
          intro S hS
          have hnot : S ∉ U.powerset.filter (fun S => 0 < probWeight U p S) := by
            rw [hempty]; exact Finset.notMem_empty S
          rw [mem_filter] at hnot
          have hnn := probWeight_nonneg (U := U) (S := S) hp0 hp1
          have hle : probWeight U p S ≤ 0 := by
            by_contra hpos
            push Not at hpos
            exact hnot ⟨hS, hpos⟩
          linarith
        linarith [sum_probWeight_powerset U p]
      obtain ⟨S₀, hS₀⟩ := hne
      rw [mem_filter] at hS₀
      exact ⟨S₀, hS₀.1, mul_lt_mul_of_pos_left (hall S₀ hS₀.1) hS₀.2⟩
  rw [← Finset.sum_mul, sum_probWeight_powerset, one_mul] at hstrict
  linarith

end FiniteProductWeight

section SpencerLowerBound

open scoped Classical

/-- All non-diagonal unordered pairs on `Fin n`. -/
def allPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e : Sym2 (Fin n) => ¬ e.IsDiag)

/-- Exact cardinality `|(allPairs n)| = C(n, 2)`. -/
lemma card_allPairs (n : ℕ) : (allPairs n).card = Nat.choose n 2 := by
  have hpow : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = Nat.choose n 2 := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  rw [← hpow]
  apply Finset.card_bij (fun e _ => Finset.univ.filter (fun v => v ∈ e))
  · intro e he
    simp only [allPairs, mem_filter, mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
      rw [mem_powersetCard]
      have hset : Finset.univ.filter (fun w => w ∈ s(u, v)) = {u, v} := by
        ext w; simp [Sym2.mem_iff]
      rw [hset]
      exact ⟨Finset.subset_univ _, Finset.card_pair huv⟩
  · intro e₁ he₁ e₂ he₂ heq
    simp only [allPairs, mem_filter, mem_univ, true_and] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hne1 : u₁ ≠ v₁ := by simpa [Sym2.mk_isDiag_iff] using he₁
        have hset1 : Finset.univ.filter (fun w => w ∈ s(u₁, v₁)) = {u₁, v₁} := by
          ext w; simp [Sym2.mem_iff]
        have hset2 : Finset.univ.filter (fun w => w ∈ s(u₂, v₂)) = {u₂, v₂} := by
          ext w; simp [Sym2.mem_iff]
        rw [hset1, hset2] at heq
        have hu1 : u₁ = u₂ ∨ u₁ = v₂ := by
          have : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self u₁ {v₁}
          simpa using this
        have hv1 : v₁ = u₂ ∨ v₁ = v₂ := by
          have : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
          simpa using this
        rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
        · exact absurd rfl hne1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne1
  · intro P hP
    rw [mem_powersetCard] at hP
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hP.2
    refine ⟨s(u, v), ?_, ?_⟩
    · simp [allPairs, Sym2.mk_isDiag_iff, huv]
    · ext w; simp [Sym2.mem_iff]

/-- The 3-element set `{x, y, f s(x, y)}` associated with a non-diagonal pair `e = s(x, y)`. -/
def tripleOf {n : ℕ} (f : Sym2 (Fin n) → Fin n) (e : Sym2 (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ∈ e ∨ v = f e)

lemma card_tripleOf {n : ℕ} {f : Sym2 (Fin n) → Fin n}
    (hf : ∀ x y : Fin n, x ≠ y → f s(x, y) ≠ x ∧ f s(x, y) ≠ y)
    {e : Sym2 (Fin n)} (he : e ∈ allPairs n) :
    (tripleOf f e).card = 3 := by
  simp only [allPairs, mem_filter, mem_univ, true_and] at he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using he
    have ⟨hfx, hfy⟩ := hf x y hxy
    have hset : tripleOf f s(x, y) = insert (f s(x, y)) {x, y} := by
      ext v
      simp only [tripleOf, mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_insert, mem_singleton]
      tauto
    rw [hset, Finset.card_insert_of_notMem, Finset.card_pair hxy]
    simp [hfx, hfy]

/-- Spencer's (1972) probabilistic deletion lemma: every valid pair mapping on `Fin n` (`n ≥ 1`)
admits an independent set of cardinality at least `(1 / 2) * √n`. -/
lemma spencer_exists_indep {n : ℕ} (hn : 1 ≤ n) (f : Sym2 (Fin n) → Fin n)
    (hf : ∀ x y : Fin n, x ≠ y → f s(x, y) ≠ x ∧ f s(x, y) ≠ y) :
    ∃ X : Finset (Fin n), IsIndependent f X ∧ (1 / 2 : ℝ) * Real.sqrt n ≤ (X.card : ℝ) := by
  set U : Finset (Fin n) := Finset.univ
  set p : ℝ := (Real.sqrt (2 * (n : ℝ)))⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsqrt2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2n_ge1 : 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [inv_eq_one_div, div_le_one hsqrt2n_pos]
    exact hsqrt2n_ge1
  let bad : Finset (Fin n) → Finset (Sym2 (Fin n)) :=
    fun S => (allPairs n).filter (fun e => tripleOf f e ⊆ S)
  -- Expected size of `S` equals `n * p`.
  have hE_card : ∑ S ∈ U.powerset, probWeight U p S * (S.card : ℝ) = (n : ℝ) * p := by
    have h1 : ∀ S ∈ U.powerset, probWeight U p S * (S.card : ℝ) =
        ∑ x ∈ U, if ({x} : Finset (Fin n)) ⊆ S then probWeight U p S else 0 := by
      intro S _
      have hcard : (S.card : ℝ) = ∑ x ∈ U, if ({x} : Finset (Fin n)) ⊆ S then (1 : ℝ) else 0 := by
        simp [U, Finset.singleton_subset_iff]
      rw [hcard, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ x ∈ U, (∑ S ∈ U.powerset, if ({x} : Finset (Fin n)) ⊆ S then probWeight U p S else 0) = p := by
      intro x _
      rw [← Finset.sum_filter, sum_probWeight_contains (Finset.subset_univ _)]
      simp
    rw [Finset.sum_congr rfl h2]
    simp [U]
  -- Expected number of bad pairs equals `C(n, 2) * p ^ 3`.
  have hE_bad : ∑ S ∈ U.powerset, probWeight U p S * ((bad S).card : ℝ) =
      (Nat.choose n 2 : ℝ) * p ^ 3 := by
    have h1 : ∀ S ∈ U.powerset, probWeight U p S * ((bad S).card : ℝ) =
        ∑ e ∈ allPairs n, if tripleOf f e ⊆ S then probWeight U p S else 0 := by
      intro S _
      have hcard : ((bad S).card : ℝ) =
          ∑ e ∈ allPairs n, if tripleOf f e ⊆ S then (1 : ℝ) else 0 := by
        simp [bad]
      rw [hcard, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ allPairs n,
        (∑ S ∈ U.powerset, if tripleOf f e ⊆ S then probWeight U p S else 0) = p ^ 3 := by
      intro e he
      rw [← Finset.sum_filter, sum_probWeight_contains (Finset.subset_univ _), card_tripleOf hf he]
    rw [Finset.sum_congr rfl h2]
    simp [card_allPairs]
  -- Combine expectations and simplify `n * p - C(n, 2) * p ^ 3 ≥ (1 / 2) * √n`.
  have hE_diff : (1 / 2 : ℝ) * Real.sqrt n ≤
      ∑ S ∈ U.powerset, probWeight U p S * ((S.card : ℝ) - ((bad S).card : ℝ)) := by
    have hlin : ∑ S ∈ U.powerset, probWeight U p S * ((S.card : ℝ) - ((bad S).card : ℝ)) =
        (n : ℝ) * p - (Nat.choose n 2 : ℝ) * p ^ 3 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hE_card, hE_bad]
    rw [hlin]
    have hch2 : (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have hnat : 2 * Nat.choose n 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right]
        have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
        rw [mul_comm, Nat.div_mul_cancel hdiv]
        have : n - 1 ≤ n := Nat.sub_le n 1
        nlinarith
      have hreal : 2 * (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    have hp2 : p ^ 2 = (2 * (n : ℝ))⁻¹ := by
      dsimp only [p]
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hterm2 : (Nat.choose n 2 : ℝ) * p ^ 3 ≤ (1 / 4 : ℝ) * ((n : ℝ) * p) := by
      have h1 : (Nat.choose n 2 : ℝ) * p ^ 3 ≤ ((n : ℝ) ^ 2 / 2) * p ^ 3 := by gcongr
      have h2 : ((n : ℝ) ^ 2 / 2) * p ^ 3 = (1 / 4 : ℝ) * ((n : ℝ) * p) := by
        calc ((n : ℝ) ^ 2 / 2) * p ^ 3
            = ((n : ℝ) ^ 2 / 2) * (p ^ 2 * p) := by ring
          _ = ((n : ℝ) ^ 2 / 2) * ((2 * (n : ℝ))⁻¹ * p) := by rw [hp2]
          _ = (1 / 4 : ℝ) * ((n : ℝ) * p) := by
              field_simp [hn_pos.ne']
              ring
      linarith
    have h34 : (1 / 2 : ℝ) * Real.sqrt n ≤ (3 / 4 : ℝ) * ((n : ℝ) * p) := by
      have hnp : (n : ℝ) * p = Real.sqrt n / Real.sqrt 2 := by
        dsimp only [p]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv, inv_eq_one_div, inv_eq_one_div]
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [hsn_pos.ne', hs2_pos.ne']
        linarith
      rw [hnp]
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]
        constructor <;> norm_num
      have hdiv : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) / Real.sqrt 2 := by
        rw [le_div_iff₀ hs2_pos]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg n)
      calc (1 / 2 : ℝ) * Real.sqrt n
          ≤ (3 / 4 : ℝ) / Real.sqrt 2 * Real.sqrt n := hmul
        _ = (3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt 2) := by ring
    linarith
  obtain ⟨S, _, hSbound⟩ := exists_ge_of_expectation hp0 hp1
    (fun S => (S.card : ℝ) - ((bad S).card : ℝ)) hE_diff
  -- Delete `f e` for each bad pair `e ∈ bad S`.
  set X : Finset (Fin n) := S \ (bad S).image f
  refine ⟨X, ?_, ?_⟩
  · intro x hx y hy hxy hfX
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
    have hfS : f s(x, y) ∈ S := (Finset.mem_sdiff.mp hfX).1
    have hnot : f s(x, y) ∉ (bad S).image f := (Finset.mem_sdiff.mp hfX).2
    apply hnot
    rw [mem_image]
    refine ⟨s(x, y), ?_, rfl⟩
    rw [mem_filter]
    refine ⟨?_, ?_⟩
    · simp [allPairs, Sym2.mk_isDiag_iff, hxy]
    · intro v hv
      simp only [tripleOf, mem_filter, mem_univ, true_and, Sym2.mem_iff] at hv
      rcases hv with (rfl | rfl) | rfl <;> assumption
  · have hcard_le : S.card ≤ X.card + (bad S).card := by
      have h1 : S.card ≤ X.card + ((bad S).image f).card := by
        have hsub : S ⊆ X ∪ (bad S).image f := by
          intro v hv
          by_cases hmem : v ∈ (bad S).image f
          · exact Finset.mem_union_right _ hmem
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hmem⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ((bad S).image f).card ≤ (bad S).card := Finset.card_image_le
      omega
    have hcard_real : (S.card : ℝ) ≤ (X.card : ℝ) + ((bad S).card : ℝ) := by exact_mod_cast hcard_le
    linarith

/-- **Spencer's Lower Bound (1972):** For every `n ≥ 1`, `(1 / 2) * √n ≤ g n`. -/
theorem erdos_1025_spencer_lower {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * Real.sqrt n ≤ (g n : ℝ) := by
  set k : ℕ := ⌈(1 / 2 : ℝ) * Real.sqrt n⌉₊
  have hk_ge : (1 / 2 : ℝ) * Real.sqrt n ≤ (k : ℝ) := Nat.le_ceil _
  have hkn : k ≤ n := by
    apply Nat.ceil_le.mpr
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : Real.sqrt n ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    linarith
  have hkg : k ≤ g n := by
    apply le_g_of_forall hkn
    intro f hf
    obtain ⟨X, hXind, hXcard⟩ := spencer_exists_indep hn f hf
    exact ⟨X, hXind, Nat.ceil_le.mpr hXcard⟩
  have hcast : (k : ℝ) ≤ (g n : ℝ) := by exact_mod_cast hkg
  exact hk_ge.trans hcast

end SpencerLowerBound

end Erdos1025
