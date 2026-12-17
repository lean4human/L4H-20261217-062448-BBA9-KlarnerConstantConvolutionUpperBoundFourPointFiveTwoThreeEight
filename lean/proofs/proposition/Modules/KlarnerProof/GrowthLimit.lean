import Mathlib.Analysis.Subadditive
import Mathlib.Tactic

namespace Klarner

open Filter
open scoped Topology

theorem growth_limit_from_supermultiplicativity (a : ℕ → ℝ) (bound : ℝ)
    (boundPositive : 0 < bound) (positive : ∀ n, 0 < a n)
    (super : ∀ m n, a m * a n ≤ a (m + n))
    (exponential : ∀ n, a n ≤ bound ^ n) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => a n ^ (n : ℝ)⁻¹) atTop (𝓝 L) ∧ L ≤ bound := by
  let b (n : ℕ) := -Real.log (a n)
  have sub : Subadditive b := by
    intro m n
    dsimp [b]
    have le := Real.log_le_log (mul_pos (positive m) (positive n)) (super m n)
    rw [Real.log_mul (positive m).ne' (positive n).ne'] at le
    linarith
  have logBound (n : ℕ) : Real.log (a n) ≤ (n : ℝ) * Real.log bound := by
    have le := Real.log_le_log (positive n) (exponential n)
    rwa [Real.log_pow] at le
  have lower : BddBelow (Set.range fun n : ℕ => b n / n) := by
    refine ⟨min 0 (-Real.log bound), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    · have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      apply (min_le_right 0 (-Real.log bound)).trans
      apply (le_div_iff₀ hp).mpr
      dsimp [b]
      have h := logBound n
      linarith
  have limit := sub.tendsto_lim lower
  have expLimit : Tendsto (fun n : ℕ => Real.exp (-(b n / n))) atTop
      (𝓝 (Real.exp (-sub.lim))) := Real.continuous_exp.continuousAt.tendsto.comp limit.neg
  refine ⟨_, expLimit.congr (fun n => ?_), ?_⟩
  · rw [Real.rpow_def_of_pos (positive n)]
    simp [b, div_eq_mul_inv]
  · have logLim : -sub.lim ≤ Real.log bound := by
      apply le_of_tendsto limit.neg
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
      have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [← neg_div]
      apply (div_le_iff₀ hp).mpr
      simp only [b, neg_neg]
      simpa [mul_comm] using logBound n
    simpa [Real.exp_log boundPositive] using Real.exp_le_exp.mpr logLim

theorem growth_limit_from_constant_multiple (a : ℕ → ℝ) (bound factor : ℝ)
    (boundPositive : 0 < bound) (positive : ∀ n, 0 < a n)
    (super : ∀ m n, a m * a n ≤ a (m + n))
    (exponential : ∀ n, a n ≤ factor * bound ^ n) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => a n ^ (n : ℝ)⁻¹) atTop (𝓝 L) ∧ L ≤ bound := by
  apply growth_limit_from_supermultiplicativity a bound boundPositive positive super
  intro n
  by_contra! larger
  have ratio : 1 < a n / bound ^ n := (lt_div_iff₀ (pow_pos boundPositive n)).mpr (by simpa)
  obtain ⟨k, above⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt ratio).eventually (eventually_gt_atTop factor))
  obtain ⟨j, hj, positiveJ⟩ : ∃ j, k ≤ j ∧ 0 < j :=
    ⟨k+1, by omega, by omega⟩
  have power (r : ℕ) : a n ^ (r+1) ≤ a ((r+1)*n) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_right ih (positive n).le).trans (super _ _)
  have powered : a n ^ j ≤ a (j*n) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positiveJ.ne'
    exact power r
  have boundJ := powered.trans (exponential (j*n))
  rw [Nat.mul_comm j n, pow_mul] at boundJ
  have ratioJ : (a n / bound^n)^j ≤ factor := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos (pow_pos boundPositive n) j)).mpr boundJ
  exact (not_lt_of_ge ratioJ) (above j hj)

end Klarner
