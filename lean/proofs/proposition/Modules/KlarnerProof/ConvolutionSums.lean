import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace Klarner

open Finset
open scoped BigOperators

noncomputable def convolution (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

noncomputable def weightedSum (ζ : ℝ) (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, a n * ζ ^ n

theorem convolution_nonneg (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) (n : ℕ) : 0 ≤ convolution a b n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)

theorem weightedSum_convolution_le (ζ : ℝ) (hζ : 0 ≤ ζ)
    (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (N : ℕ) :
    weightedSum ζ (convolution a b) N ≤ weightedSum ζ a N * weightedSum ζ b N := by
  let count : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  let value : ℕ × ℕ → ℝ := fun p => (a p.1 * ζ ^ p.1) * (b p.2 * ζ ^ p.2)
  let square := (range N).product (range N)
  let triangle := square.filter fun p => count p ∈ range N
  have fiber (n : ℕ) (hn : n ∈ range N) :
      triangle.filter (fun p => count p = n) = Finset.HasAntidiagonal.antidiagonal n := by
    ext p
    simp only [triangle, square, mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    refine ⟨fun h => h.2, fun hp => ?_⟩
    change p.1 + p.2 = n at hp
    have hsum : p.1 + p.2 < N := hp ▸ mem_range.mp hn
    exact ⟨⟨Finset.mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
      mem_range.mpr hsum⟩, hp⟩
  have value_eq (n : ℕ) (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal n) :
      a p.1 * b p.2 * ζ ^ n = value p := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    exact mul_mul_mul_comm _ _ _ _
  calc
    weightedSum ζ (convolution a b) N =
        ∑ n ∈ range N, ∑ p ∈ triangle.filter (fun p => count p = n), value p := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [convolution, Finset.sum_mul, fiber n hn]
      exact Finset.sum_congr rfl (value_eq n)
    _ = ∑ p ∈ triangle, value p := by
      exact Finset.sum_fiberwise_of_maps_to (fun p hp => (mem_filter.mp hp).2) _
    _ ≤ ∑ p ∈ square, value p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p _ _
      exact mul_nonneg (mul_nonneg (ha _) (pow_nonneg hζ _))
        (mul_nonneg (hb _) (pow_nonneg hζ _))
    _ = weightedSum ζ a N * weightedSum ζ b N := by
      rw [weightedSum, weightedSum, Finset.sum_mul_sum]
      exact Finset.sum_product _ _ _

theorem weightedSum_nonneg (ζ : ℝ) (hζ : 0 ≤ ζ) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (N : ℕ) : 0 ≤ weightedSum ζ a N :=
  Finset.sum_nonneg fun n _ => mul_nonneg (ha n) (pow_nonneg hζ n)

theorem weightedSum_coefficient_le (a : ℕ → ℝ) (ζ cap : ℝ) (hζ : 0 < ζ)
    (ha : ∀ n, 0 ≤ a n) (hcap : ∀ N, weightedSum ζ a N ≤ cap) (n : ℕ) :
    a n ≤ cap * ζ⁻¹ ^ n := by
  have hterm : a n * ζ ^ n ≤ weightedSum ζ a (n + 1) :=
    Finset.single_le_sum (fun i _ => mul_nonneg (ha i) (pow_nonneg hζ.le i))
      (mem_range.mpr (Nat.lt_succ_self n))
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hζ n)]
  exact hterm.trans (hcap (n + 1))

theorem weightedSum_triple_convolution_le (ζ : ℝ) (hζ : 0 ≤ ζ)
    (a b c : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, 0 ≤ c n) (N : ℕ) :
    weightedSum ζ (convolution (convolution a b) c) N ≤
      weightedSum ζ a N * weightedSum ζ b N * weightedSum ζ c N := by
  exact (weightedSum_convolution_le ζ hζ (convolution a b) c
    (convolution_nonneg a b ha hb) hc N).trans
    (mul_le_mul_of_nonneg_right (weightedSum_convolution_le ζ hζ a b ha hb N)
      (weightedSum_nonneg ζ hζ c hc N))

theorem weightedSum_convolution_succ_le (ζ : ℝ) (hζ : 0 ≤ ζ)
    (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (N : ℕ) :
    weightedSum ζ (convolution a b) (N + 1) ≤
      weightedSum ζ a N * weightedSum ζ b N := by
  let cut (f : ℕ → ℝ) (i : ℕ) := if i < N then f i else 0
  have sameConvolution (n : ℕ) (hn : n ∈ range (N + 1)) :
      convolution a b n = convolution (cut a) (cut b) n := by
    apply Finset.sum_congr rfl
    intro p hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hn' := mem_range.mp hn
    by_cases hi : p.1 < N
    · by_cases hj : p.2 < N
      · simp [cut, hi, hj]
      · have hz : p.1 = 0 := by omega
        simp [cut, hj, hz, ha0]
    · have hz : p.2 = 0 := by omega
      simp [cut, hi, hz, hb0]
  have sameWeightedConvolution :
      weightedSum ζ (convolution a b) (N + 1) =
        weightedSum ζ (convolution (cut a) (cut b)) (N + 1) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [sameConvolution n hn]
  have weightedCut (f : ℕ → ℝ) :
      weightedSum ζ (cut f) (N + 1) = weightedSum ζ f N := by
    unfold weightedSum
    rw [Finset.sum_range_succ]
    simp only [cut, lt_irrefl, ite_false, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i hi => by simp [mem_range.mp hi]
  have cutNonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (i : ℕ) : 0 ≤ cut f i := by
    dsimp [cut]
    split
    · exact hf i
    · exact le_rfl
  rw [sameWeightedConvolution, ← weightedCut a, ← weightedCut b]
  exact weightedSum_convolution_le ζ hζ (cut a) (cut b) (cutNonneg a ha) (cutNonneg b hb) (N + 1)

def delay (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a n

def seed : ℕ → ℝ := fun n => if n = 1 then 1 else 0

theorem weightedSum_add (ζ : ℝ) (a b : ℕ → ℝ) (N : ℕ) :
    weightedSum ζ (fun n => a n + b n) N =
      weightedSum ζ a N + weightedSum ζ b N := by
  simp only [weightedSum, add_mul, Finset.sum_add_distrib]

theorem weightedSum_mono_coefficient (ζ : ℝ) (hζ : 0 ≤ ζ) (a b : ℕ → ℝ)
    (N : ℕ) (hle : ∀ n < N, a n ≤ b n) :
    weightedSum ζ a N ≤ weightedSum ζ b N :=
  Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
    (hle n (mem_range.mp hn)) (pow_nonneg hζ n)

theorem weightedSum_mono_cutoff (ζ : ℝ) (hζ : 0 ≤ ζ) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) {M N : ℕ} (hle : M ≤ N) :
    weightedSum ζ a M ≤ weightedSum ζ a N := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
  intro n _ _
  exact mul_nonneg (ha n) (pow_nonneg hζ n)

theorem weightedSum_delay (ζ : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    weightedSum ζ (delay a) (N + 1) = ζ * weightedSum ζ a N := by
  induction N with
  | zero => simp [weightedSum, delay]
  | succ N ih =>
    unfold weightedSum at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun n => a n * ζ ^ n), ih]
    simp only [delay, pow_succ, mul_add]
    rw [mul_left_comm ζ, mul_comm ζ, mul_comm (ζ ^ N) ζ]

theorem weightedSum_delay_twice_le (ζ : ℝ) (hζ : 0 ≤ ζ) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    weightedSum ζ (delay (delay a)) (N + 1) ≤ ζ ^ 2 * weightedSum ζ a N := by
  cases N with
  | zero => simp [weightedSum, delay]
  | succ N =>
    rw [weightedSum_delay, weightedSum_delay, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (weightedSum_mono_cutoff ζ hζ a ha (Nat.le_succ N)) hζ) hζ

theorem weightedSum_seed_le (ζ : ℝ) (hζ : 0 ≤ ζ) (N : ℕ) :
    weightedSum ζ seed N ≤ ζ := by
  unfold weightedSum
  simp only [seed, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', pow_one]
  split
  · exact le_rfl
  · exact hζ

theorem convolution_zero (a b : ℕ → ℝ) :
    convolution a b 0 = a 0 * b 0 := by
  simp [convolution]

theorem weightedSum_triple_convolution_succ_le (ζ : ℝ) (hζ : 0 ≤ ζ)
    (a b c : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, 0 ≤ c n) (ha0 : a 0 = 0)
    (hc0 : c 0 = 0) (N : ℕ) :
    weightedSum ζ (convolution (convolution a b) c) (N + 1) ≤
      weightedSum ζ a N * weightedSum ζ b N * weightedSum ζ c N := by
  have innerZero : convolution a b 0 = 0 := by rw [convolution_zero, ha0, zero_mul]
  exact (weightedSum_convolution_succ_le ζ hζ (convolution a b) c
    (convolution_nonneg a b ha hb) hc innerZero hc0 N).trans
      (mul_le_mul_of_nonneg_right (weightedSum_convolution_le ζ hζ a b ha hb N)
        (weightedSum_nonneg ζ hζ c hc N))

end Klarner
