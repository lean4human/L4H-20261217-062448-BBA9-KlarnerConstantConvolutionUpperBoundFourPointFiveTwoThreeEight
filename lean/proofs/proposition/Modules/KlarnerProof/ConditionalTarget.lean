import KlarnerProof.GrowthLimit
import KlarnerProof.BuiGeneratingBound
import KlarnerProof.Supermultiplicativity

namespace Klarner

open Filter
open scoped Topology

def FixedPolyominoGrowthBound : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => fixedN37 n ^ (n : ℝ)⁻¹) atTop (𝓝 L) ∧
    L ≤ 45238 / 10000

theorem target_of_marked_recurrences (a : Neighborhood → ℕ → ℝ)
    (rules : BuiRecurrences a)
    (countsG : a .G = gMarkCount) :
    FixedPolyominoGrowthBound := by
  apply growth_limit_from_constant_multiple fixedN37 (45238 / 10000) 1
    (by norm_num) fixedN37_pos fixedN37_super
  intro n
  by_cases hn : n = 0
  · subst n
    norm_num [fixedN37, fixed37]
  · have hfixed := fixedN37_le_gMarkCount n (Nat.pos_of_ne_zero hn)
    have hcoe := bui_coefficients_le a rules .G n
    rw [countsG] at hcoe
    exact hfixed.trans (hcoe.trans (mul_le_mul_of_nonneg_right
      (by norm_num [cap]) (pow_nonneg (by norm_num) n)))

end Klarner
