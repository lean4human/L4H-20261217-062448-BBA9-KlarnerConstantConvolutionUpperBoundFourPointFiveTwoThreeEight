import KlarnerProof.ConvolutionSums
import Mathlib.Tactic.NormNum

/- The coefficient inequalities and rational supersolution are from Vuong Bui,
Theorem 2 and Lemma 4, arXiv:2511.00461v2. -/

namespace Klarner

inductive Neighborhood where
  | C | D | E | F | G | H | P | Q | R | S | T | U | V | W | X | Y | Z

noncomputable def root : ℝ := 10000 / 45238

theorem root_pos : 0 < root := by norm_num [root]

noncomputable def cap : Neighborhood → ℝ
  | .C => 871/2500
  | .D => 2157/5000
  | .E => 2879/5000
  | .F => 1003/625
  | .G => 4757/5000
  | .H => 1851/2500
  | .P => 3267/5000
  | .Q => 939/2500
  | .R => 599/2500
  | .S => 309/1000
  | .T => 727/2500
  | .U => 633/1250
  | .V => 621/5000
  | .W => 509/5000
  | .X => 833/5000
  | .Y => 689/5000
  | .Z => 567/5000

theorem cap_nonneg (kind : Neighborhood) : 0 ≤ cap kind := by
  cases kind <;> norm_num [cap]

/-- Bui's coefficient inequalities, extended to degree zero by zero and to
degree one by the source's initial values. -/
structure BuiRecurrences (a : Neighborhood → ℕ → ℝ) : Prop where
  nonneg : ∀ kind n, 0 ≤ a kind n
  zero : ∀ kind, a kind 0 = 0
  C : ∀ n, a .C n ≤ seed n + (delay (a .E)) n
  D : ∀ n, a .D n ≤ seed n + (delay (a .G)) n
  E : ∀ n, a .E n ≤ seed n + (delay (a .F)) n
  F : ∀ n, a .F n ≤ (a .G) n + (a .P) n
  G : ∀ n, a .G n ≤ (a .E) n + (a .Q) n
  H : ∀ n, a .H n ≤ (a .D) n + (a .S) n
  P : ∀ n, a .P n ≤ (convolution (a .E) (a .H)) n +
    (convolution (a .Q) (a .D)) n +
    (convolution (a .X) (a .R)) n +
    (convolution (a .V) (a .Y)) n +
    (convolution (convolution (a .U) (a .Y)) (a .Z)) n
  Q : ∀ n, a .Q n ≤ (delay (a .G)) n +
    (delay (convolution (a .G) (a .E))) n +
    (delay (delay (a .U))) n +
    (delay (delay (convolution (a .T) (a .G)))) n +
    (delay (delay (convolution (a .R) (a .U)))) n
  R : ∀ n, a .R n ≤ (a .Y) n + (a .W) n
  S : ∀ n, a .S n ≤ (delay (a .G)) n +
    (delay (convolution (a .E) (a .E))) n +
    (delay (delay (a .T))) n +
    (delay (delay (convolution (a .X) (a .G)))) n +
    (delay (delay (convolution (a .Y) (a .U)))) n
  T : ∀ n, a .T n ≤ (a .X) n + (a .V) n
  U : ∀ n, a .U n ≤ (convolution (a .D) (a .H)) n +
    (convolution (a .S) (a .D)) n +
    (convolution (a .Y) (a .R)) n +
    (convolution (a .W) (a .Y)) n +
    (convolution (convolution (a .U) (a .Z)) (a .Z)) n
  V : ∀ n, a .V n ≤ (delay (a .S)) n +
    (delay (delay (convolution (a .G) (a .G)))) n +
    (delay (delay (convolution (a .T) (a .E)))) n +
    (delay (delay (convolution (a .R) (a .T)))) n
  W : ∀ n, a .W n ≤ (delay (a .S)) n +
    (delay (delay (convolution (a .E) (a .G)))) n +
    (delay (delay (convolution (a .X) (a .E)))) n +
    (delay (delay (convolution (a .Y) (a .T)))) n
  X : ∀ n, a .X n ≤ (delay (a .D)) n + (delay (delay (a .G))) n + (delay (delay (a .U))) n
  Y : ∀ n, a .Y n ≤ (delay (a .C)) n + (delay (delay (a .G))) n + (delay (delay (a .T))) n
  Z : ∀ n, a .Z n ≤ (delay (a .C)) n + (delay (delay (a .E))) n + (delay (delay (a .X))) n

theorem bui_weighted_sums_le (a : Neighborhood → ℕ → ℝ) (rules : BuiRecurrences a) :
    ∀ N kind, weightedSum root (a kind) N ≤ cap kind := by
  intro N
  induction N with
  | zero =>
    intro kind
    simpa [weightedSum] using cap_nonneg kind
  | succ N ih =>
    have shift (x : Neighborhood) :
        weightedSum root (delay (a x)) (N + 1) ≤ root * cap x := by
      rw [weightedSum_delay]
      exact mul_le_mul_of_nonneg_left (ih x) root_pos.le
    have shiftTwice (x : Neighborhood) :
        weightedSum root (delay (delay (a x))) (N + 1) ≤ root ^ 2 * cap x := by
      exact (weightedSum_delay_twice_le root root_pos.le (a x) (rules.nonneg x) N).trans
        (mul_le_mul_of_nonneg_left (ih x) (sq_nonneg root))
    have pair (x y : Neighborhood) :
        weightedSum root (convolution (a x) (a y)) N ≤ cap x * cap y := by
      exact (weightedSum_convolution_le root root_pos.le (a x) (a y)
        (rules.nonneg x) (rules.nonneg y) N).trans
        (mul_le_mul (ih x) (ih y)
          (weightedSum_nonneg root root_pos.le (a y) (rules.nonneg y) N) (cap_nonneg x))
    have pairShift (x y : Neighborhood) :
        weightedSum root (delay (convolution (a x) (a y))) (N + 1) ≤
          root * (cap x * cap y) := by
      rw [weightedSum_delay]
      exact mul_le_mul_of_nonneg_left (pair x y) root_pos.le
    have pairShiftTwice (x y : Neighborhood) :
        weightedSum root (delay (delay (convolution (a x) (a y)))) (N + 1) ≤
          root ^ 2 * (cap x * cap y) := by
      exact (weightedSum_delay_twice_le root root_pos.le _
        (convolution_nonneg (a x) (a y) (rules.nonneg x) (rules.nonneg y)) N).trans
        (mul_le_mul_of_nonneg_left (pair x y) (sq_nonneg root))
    have pairNext (x y : Neighborhood) :
        weightedSum root (convolution (a x) (a y)) (N + 1) ≤ cap x * cap y := by
      exact (weightedSum_convolution_succ_le root root_pos.le (a x) (a y)
        (rules.nonneg x) (rules.nonneg y) (rules.zero x) (rules.zero y) N).trans
        (mul_le_mul (ih x) (ih y)
          (weightedSum_nonneg root root_pos.le (a y) (rules.nonneg y) N) (cap_nonneg x))
    have tripleNext (x y z : Neighborhood) :
        weightedSum root (convolution (convolution (a x) (a y)) (a z)) (N + 1) ≤
          cap x * cap y * cap z := by
      apply (weightedSum_triple_convolution_succ_le root root_pos.le (a x) (a y) (a z)
        (rules.nonneg x) (rules.nonneg y) (rules.nonneg z) (rules.zero x) (rules.zero z) N).trans
      apply mul_le_mul _ (ih z)
        (weightedSum_nonneg root root_pos.le (a z) (rules.nonneg z) N)
        (mul_nonneg (cap_nonneg x) (cap_nonneg y))
      exact mul_le_mul (ih x) (ih y)
        (weightedSum_nonneg root root_pos.le (a y) (rules.nonneg y) N) (cap_nonneg x)
    have boundC : weightedSum root (a .C) (N + 1) ≤ cap .C := by
      calc
        _ ≤ weightedSum root (fun n => seed n + (delay (a .E)) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.C n)
        _ ≤ root + root * cap .E := by
          simp only [weightedSum_add]
          exact add_le_add ((weightedSum_seed_le root root_pos.le _)) (shift .E)
        _ ≤ _ := by norm_num [cap, root]
    have boundD : weightedSum root (a .D) (N + 1) ≤ cap .D := by
      calc
        _ ≤ weightedSum root (fun n => seed n + (delay (a .G)) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.D n)
        _ ≤ root + root * cap .G := by
          simp only [weightedSum_add]
          exact add_le_add ((weightedSum_seed_le root root_pos.le _)) (shift .G)
        _ ≤ _ := by norm_num [cap, root]
    have boundE : weightedSum root (a .E) (N + 1) ≤ cap .E := by
      calc
        _ ≤ weightedSum root (fun n => seed n + (delay (a .F)) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.E n)
        _ ≤ root + root * cap .F := by
          simp only [weightedSum_add]
          exact add_le_add ((weightedSum_seed_le root root_pos.le _)) (shift .F)
        _ ≤ _ := by norm_num [cap, root]
    have boundP : weightedSum root (a .P) (N + 1) ≤ cap .P := by
      calc
        _ ≤ weightedSum root (fun n => (convolution (a .E) (a .H)) n +
              (convolution (a .Q) (a .D)) n +
              (convolution (a .X) (a .R)) n +
              (convolution (a .V) (a .Y)) n +
              (convolution (convolution (a .U) (a .Y)) (a .Z)) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.P n)
        _ ≤ cap .E * cap .H +
              cap .Q * cap .D +
              cap .X * cap .R +
              cap .V * cap .Y +
              cap .U * cap .Y * cap .Z := by
          simp only [weightedSum_add]
          exact add_le_add (add_le_add (add_le_add (add_le_add ((pairNext .E .H)) (pairNext .Q .D)) (pairNext .X .R)) (pairNext .V .Y)) (tripleNext .U .Y .Z)
        _ ≤ _ := by norm_num [cap, root]
    have boundQ : weightedSum root (a .Q) (N + 1) ≤ cap .Q := by
      calc
        _ ≤ weightedSum root (fun n => (delay (a .G)) n +
              (delay (convolution (a .G) (a .E))) n +
              (delay (delay (a .U))) n +
              (delay (delay (convolution (a .T) (a .G)))) n +
              (delay (delay (convolution (a .R) (a .U)))) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.Q n)
        _ ≤ root * cap .G +
              root * (cap .G * cap .E) +
              root ^ 2 * cap .U +
              root ^ 2 * (cap .T * cap .G) +
              root ^ 2 * (cap .R * cap .U) := by
          simp only [weightedSum_add]
          exact add_le_add (add_le_add (add_le_add (add_le_add ((shift .G)) (pairShift .G .E)) (shiftTwice .U)) (pairShiftTwice .T .G)) (pairShiftTwice .R .U)
        _ ≤ _ := by norm_num [cap, root]
    have boundS : weightedSum root (a .S) (N + 1) ≤ cap .S := by
      calc
        _ ≤ weightedSum root (fun n => (delay (a .G)) n +
              (delay (convolution (a .E) (a .E))) n +
              (delay (delay (a .T))) n +
              (delay (delay (convolution (a .X) (a .G)))) n +
              (delay (delay (convolution (a .Y) (a .U)))) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.S n)
        _ ≤ root * cap .G +
              root * (cap .E * cap .E) +
              root ^ 2 * cap .T +
              root ^ 2 * (cap .X * cap .G) +
              root ^ 2 * (cap .Y * cap .U) := by
          simp only [weightedSum_add]
          exact add_le_add (add_le_add (add_le_add (add_le_add ((shift .G)) (pairShift .E .E)) (shiftTwice .T)) (pairShiftTwice .X .G)) (pairShiftTwice .Y .U)
        _ ≤ _ := by norm_num [cap, root]
    have boundU : weightedSum root (a .U) (N + 1) ≤ cap .U := by
      calc
        _ ≤ weightedSum root (fun n => (convolution (a .D) (a .H)) n +
              (convolution (a .S) (a .D)) n +
              (convolution (a .Y) (a .R)) n +
              (convolution (a .W) (a .Y)) n +
              (convolution (convolution (a .U) (a .Z)) (a .Z)) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.U n)
        _ ≤ cap .D * cap .H +
              cap .S * cap .D +
              cap .Y * cap .R +
              cap .W * cap .Y +
              cap .U * cap .Z * cap .Z := by
          simp only [weightedSum_add]
          exact add_le_add (add_le_add (add_le_add (add_le_add ((pairNext .D .H)) (pairNext .S .D)) (pairNext .Y .R)) (pairNext .W .Y)) (tripleNext .U .Z .Z)
        _ ≤ _ := by norm_num [cap, root]
    have boundV : weightedSum root (a .V) (N + 1) ≤ cap .V := by
      calc
        _ ≤ weightedSum root (fun n => (delay (a .S)) n +
              (delay (delay (convolution (a .G) (a .G)))) n +
              (delay (delay (convolution (a .T) (a .E)))) n +
              (delay (delay (convolution (a .R) (a .T)))) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.V n)
        _ ≤ root * cap .S +
              root ^ 2 * (cap .G * cap .G) +
              root ^ 2 * (cap .T * cap .E) +
              root ^ 2 * (cap .R * cap .T) := by
          simp only [weightedSum_add]
          exact add_le_add (add_le_add (add_le_add ((shift .S)) (pairShiftTwice .G .G)) (pairShiftTwice .T .E)) (pairShiftTwice .R .T)
        _ ≤ _ := by norm_num [cap, root]
    have boundW : weightedSum root (a .W) (N + 1) ≤ cap .W := by
      calc
        _ ≤ weightedSum root (fun n => (delay (a .S)) n +
              (delay (delay (convolution (a .E) (a .G)))) n +
              (delay (delay (convolution (a .X) (a .E)))) n +
              (delay (delay (convolution (a .Y) (a .T)))) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.W n)
        _ ≤ root * cap .S +
              root ^ 2 * (cap .E * cap .G) +
              root ^ 2 * (cap .X * cap .E) +
              root ^ 2 * (cap .Y * cap .T) := by
          simp only [weightedSum_add]
          exact add_le_add (add_le_add (add_le_add ((shift .S)) (pairShiftTwice .E .G)) (pairShiftTwice .X .E)) (pairShiftTwice .Y .T)
        _ ≤ _ := by norm_num [cap, root]
    have boundX : weightedSum root (a .X) (N + 1) ≤ cap .X := by
      calc
        _ ≤ weightedSum root (fun n => (delay (a .D)) n + (delay (delay (a .G))) n + (delay (delay (a .U))) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.X n)
        _ ≤ root * cap .D + root ^ 2 * cap .G + root ^ 2 * cap .U := by
          simp only [weightedSum_add]
          exact add_le_add (add_le_add ((shift .D)) (shiftTwice .G)) (shiftTwice .U)
        _ ≤ _ := by norm_num [cap, root]
    have boundY : weightedSum root (a .Y) (N + 1) ≤ cap .Y := by
      calc
        _ ≤ weightedSum root (fun n => (delay (a .C)) n + (delay (delay (a .G))) n + (delay (delay (a .T))) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.Y n)
        _ ≤ root * cap .C + root ^ 2 * cap .G + root ^ 2 * cap .T := by
          simp only [weightedSum_add]
          exact add_le_add (add_le_add ((shift .C)) (shiftTwice .G)) (shiftTwice .T)
        _ ≤ _ := by norm_num [cap, root]
    have boundZ : weightedSum root (a .Z) (N + 1) ≤ cap .Z := by
      calc
        _ ≤ weightedSum root (fun n => (delay (a .C)) n + (delay (delay (a .E))) n + (delay (delay (a .X))) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.Z n)
        _ ≤ root * cap .C + root ^ 2 * cap .E + root ^ 2 * cap .X := by
          simp only [weightedSum_add]
          exact add_le_add (add_le_add ((shift .C)) (shiftTwice .E)) (shiftTwice .X)
        _ ≤ _ := by norm_num [cap, root]
    have boundG : weightedSum root (a .G) (N + 1) ≤ cap .G := by
      calc
        _ ≤ weightedSum root (fun n => (a .E) n + (a .Q) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.G n)
        _ ≤ cap .E + cap .Q := by
          simp only [weightedSum_add]
          exact add_le_add ((boundE)) (boundQ)
        _ ≤ _ := by norm_num [cap, root]
    have boundF : weightedSum root (a .F) (N + 1) ≤ cap .F := by
      calc
        _ ≤ weightedSum root (fun n => (a .G) n + (a .P) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.F n)
        _ ≤ cap .G + cap .P := by
          simp only [weightedSum_add]
          exact add_le_add ((boundG)) (boundP)
        _ ≤ _ := by norm_num [cap, root]
    have boundH : weightedSum root (a .H) (N + 1) ≤ cap .H := by
      calc
        _ ≤ weightedSum root (fun n => (a .D) n + (a .S) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.H n)
        _ ≤ cap .D + cap .S := by
          simp only [weightedSum_add]
          exact add_le_add ((boundD)) (boundS)
        _ ≤ _ := by norm_num [cap, root]
    have boundR : weightedSum root (a .R) (N + 1) ≤ cap .R := by
      calc
        _ ≤ weightedSum root (fun n => (a .Y) n + (a .W) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.R n)
        _ ≤ cap .Y + cap .W := by
          simp only [weightedSum_add]
          exact add_le_add ((boundY)) (boundW)
        _ ≤ _ := by norm_num [cap, root]
    have boundT : weightedSum root (a .T) (N + 1) ≤ cap .T := by
      calc
        _ ≤ weightedSum root (fun n => (a .X) n + (a .V) n) (N + 1) :=
          weightedSum_mono_coefficient root root_pos.le _ _ _ (fun n _ => rules.T n)
        _ ≤ cap .X + cap .V := by
          simp only [weightedSum_add]
          exact add_le_add ((boundX)) (boundV)
        _ ≤ _ := by norm_num [cap, root]

    intro kind
    cases kind <;> assumption

theorem bui_coefficients_le (a : Neighborhood → ℕ → ℝ) (rules : BuiRecurrences a)
    (kind : Neighborhood) (n : ℕ) :
    a kind n ≤ cap kind * (45238 / 10000 : ℝ) ^ n := by
  have invRoot : root⁻¹ = (45238 / 10000 : ℝ) := by norm_num [root]
  rw [← invRoot]
  exact weightedSum_coefficient_le (a kind) root (cap kind) root_pos
    (rules.nonneg kind) (fun N => bui_weighted_sums_le a rules N kind) n

end Klarner
