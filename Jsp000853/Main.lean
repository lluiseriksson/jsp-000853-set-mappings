import Jsp000853.Defs
import Jsp000853.LowerBound
import Jsp000853.UpperBound
import Mathlib.Analysis.Asymptotics.Defs

/-!
# JSP-000853 (Erdős Problem #1025) — Main Asymptotic Theorem

Combines Spencer's (1972) probabilistic deletion lower bound (`g n ≥ (1 / 2) * √n` for all `n ≥ 1`)
and Conlon, Fox, and Sudakov's (2016) deterministic grid upper bound (`g n ≤ 3 * √n` for all
`n ≥ 4`) to prove the exact canonical theorem of Erdős Problem #1025 (`JSP-000853`):
`(fun n : ℕ => (g n : ℝ)) =Θ[atTop] fun n : ℕ => √n`.
-/

namespace Erdos1025

open Filter Asymptotics Real

/-- **Resolution of Erdős Problem #1025 (`JSP-000853` — Erdős–Hajnal 1958, Spencer 1972,
Conlon–Fox–Sudakov 2016):**
The guaranteed independent-set size `g n` for pair mappings `f : Sym2 (Fin n) → Fin n` satisfying
`f s(x, y) ∉ {x, y}` satisfies `g n = Θ(√n)`. -/
theorem erdos_1025 : (fun n : ℕ => (g n : ℝ)) =Θ[atTop] fun n : ℕ => Real.sqrt n := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3, ?_⟩
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact erdos_1025_cfs_upper hn
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h := erdos_1025_spencer_lower hn
    linarith

end Erdos1025
