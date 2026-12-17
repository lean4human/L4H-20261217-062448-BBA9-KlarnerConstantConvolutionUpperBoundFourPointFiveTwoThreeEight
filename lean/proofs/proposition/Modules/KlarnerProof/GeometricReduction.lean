import KlarnerProof.ConditionalTarget
import KlarnerProof.XRecurrence

namespace Klarner

private theorem delayed_count_le {source dest : Neighborhood}
    (initial : startsAtOne source = 1)
    (remove : ∀ k, count source (k + 2) ≤ count dest (k + 1)) :
    ∀ n, count source n ≤ seed n + delay (count dest) n := by
  intro n
  rcases n with _ | _ | k
  · simp [count_zero, seed, delay]
  · simp [count_one, initial, count_zero, seed, delay]
  · simpa [seed, delay, Nat.succ_ne_zero] using remove k

/-- These are precisely the six geometric inequalities of Lemma 4 still
needed after the one-cell and two-cell deletions and the same-size partitions. -/
structure RemainingBuiInequalities : Prop where
  P : ∀ n, count .P n ≤ convolution (count .E) (count .H) n +
    convolution (count .Q) (count .D) n + convolution (count .X) (count .R) n +
    convolution (count .V) (count .Y) n +
    convolution (convolution (count .U) (count .Y)) (count .Z) n
  Q : ∀ n, count .Q n ≤ delay (count .G) n +
    delay (convolution (count .G) (count .E)) n +
    delay (delay (count .U)) n + delay (delay (convolution (count .T) (count .G))) n +
    delay (delay (convolution (count .R) (count .U))) n
  S : ∀ n, count .S n ≤ delay (count .G) n +
    delay (convolution (count .E) (count .E)) n +
    delay (delay (count .T)) n + delay (delay (convolution (count .X) (count .G))) n +
    delay (delay (convolution (count .Y) (count .U))) n
  U : ∀ n, count .U n ≤ convolution (count .D) (count .H) n +
    convolution (count .S) (count .D) n + convolution (count .Y) (count .R) n +
    convolution (count .W) (count .Y) n +
    convolution (convolution (count .U) (count .Z)) (count .Z) n
  V : ∀ n, count .V n ≤ delay (count .S) n +
    delay (delay (convolution (count .G) (count .G))) n +
    delay (delay (convolution (count .T) (count .E))) n +
    delay (delay (convolution (count .R) (count .T))) n
  W : ∀ n, count .W n ≤ delay (count .S) n +
    delay (delay (convolution (count .E) (count .G))) n +
    delay (delay (convolution (count .X) (count .E))) n +
    delay (delay (convolution (count .Y) (count .T))) n

theorem target_of_geometric_inequalities (remaining : RemainingBuiInequalities) :
    FixedPolyominoGrowthBound := by
  refine target_of_marked_recurrences count ?_ count_G
  exact {
    nonneg := count_nonneg
    zero := count_zero
    C := delayed_count_le rfl count_C_le
    D := delayed_count_le rfl count_D_le
    E := delayed_count_le rfl count_E_le
    F := fun n => (count_F n).le
    G := fun n => (count_G_split n).le
    H := fun n => (count_H n).le
    P := remaining.P
    Q := remaining.Q
    R := fun n => (count_R n).le
    S := remaining.S
    T := fun n => (count_T n).le
    U := remaining.U
    V := remaining.V
    W := remaining.W
    X := count_X_le
    Y := count_Y_le
    Z := count_Z_le
  }

end Klarner
