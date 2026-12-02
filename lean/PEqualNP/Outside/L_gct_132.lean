import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_132

open Finset Polynomial

lemma prod_six : (∏ j ∈ range 6, (X - C ((j : ℤ) + 1))) =
    (X - 1) * (X - 2) * (X - 3) * (X - 4) * (X - 5) * (X - 6) := by
  rw [prod_range_succ, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_succ,
    prod_range_succ, prod_range_zero, one_mul]
  rfl

lemma hprod :
    (∏ j ∈ range 6, (X - C ((j : ℤ) + 1))) * (180 + 99 * X - X ^ 2) =
      ((360 - 342 * X + 42 * X ^ 3 : Polynomial ℤ) ^ 2 -
        (119 * X ^ 2 - 60 * X ^ 3 + X ^ 4) ^ 2) := by
  rw [show (∏ j ∈ range 6, (X - C ((j : ℤ) + 1))) =
        (X - 1) * (X - 2) * (X - 3) * (X - 4) * (X - 5) * (X - 6) from prod_six]
  ring

lemma P_monic : (∏ j ∈ range 6, (X - C ((j : ℤ) + 1))).Monic := by
  rw [prod_six]
  repeat' apply Monic.mul
  all_goals exact monic_X_sub_C _

lemma q_ne : (180 + 99 * X - X ^ 2 : Polynomial ℤ) ≠ 0 := by
  intro h
  have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
  simp at this

lemma f_ne : ((360 - 342 * X + 42 * X ^ 3 : Polynomial ℤ) ^ 2 -
      (119 * X ^ 2 - 60 * X ^ 3 + X ^ 4) ^ 2) ≠ 0 := by
  rw [← hprod]
  exact mul_ne_zero (Monic.ne_zero P_monic) q_ne

end PEqualNP.Outside.L_gct_132

theorem PEqualNP.Outside.L_gct_132 : (∏ j ∈ Finset.range 6, (Polynomial.X - Polynomial.C ((j : ℤ) + 1))) ∣ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ∧ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ≠ 0 := by
  refine ⟨Dvd.intro (180 + 99 * Polynomial.X - Polynomial.X ^ 2)
      (PEqualNP.Outside.L_gct_132.hprod),
    fun h => absurd h PEqualNP.Outside.L_gct_132.f_ne⟩
