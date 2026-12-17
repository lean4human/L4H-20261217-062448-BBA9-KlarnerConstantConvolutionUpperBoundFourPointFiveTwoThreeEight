import KlarnerProof.LocalPartitions
import KlarnerProof.GeometricReduction

/- The cases follow Appendix B, pages 19 to 21 of Vuong Bui, arXiv:2511.00461v2.
Each local placement specifies the retained cells and an inverse grid symmetry.
A cell listed as optional is assigned to its piece when the source shape contains it. -/

namespace Klarner

private def LocalPattern.require (pattern : LocalPattern) (cell : Cell37) : LocalPattern :=
  ⟨insert cell pattern.occupied, pattern.empty⟩

private def LocalPattern.forbid (pattern : LocalPattern) (cell : Cell37) : LocalPattern :=
  ⟨pattern.occupied, insert cell pattern.empty⟩

private noncomputable def localCount (pattern : LocalPattern) : ℕ → ℝ :=
  markedCount (fun s p => pattern.matches (relativeShape s p))

private theorem localCount_split (pattern : LocalPattern) (cell : Cell37) (n : ℕ) :
    localCount pattern n = localCount (pattern.forbid cell) n + localCount (pattern.require cell) n := by
  have sameAbsent :
      (fun s p => pattern.matches (relativeShape s p) ∧ move37 p cell ∉ s) =
      (fun s p => (pattern.forbid cell).matches (relativeShape s p)) := by
    funext s p
    apply propext
    simp only [LocalPattern.forbid, LocalPattern.matches, Finset.mem_insert, forall_eq_or_imp,
      mem_relativeShape, and_assoc]
    tauto
  have samePresent :
      (fun s p => pattern.matches (relativeShape s p) ∧ move37 p cell ∈ s) =
      (fun s p => (pattern.require cell).matches (relativeShape s p)) := by
    funext s p
    apply propext
    simp only [LocalPattern.require, LocalPattern.matches, Finset.insert_subset_iff, mem_relativeShape]
    tauto
  unfold localCount
  rw [markedCount_split _ (fun p => move37 p cell), sameAbsent, samePresent]

private theorem localCount_neighborhood (kind : Neighborhood) (n : ℕ) :
    localCount (neighborhoodPattern kind) n = count kind n := by
  unfold localCount count markedCount
  split
  · rfl
  · apply Finset.sum_congr rfl
    intro s _
    apply congrArg (fun cells : Shape37 => (cells.card : ℝ))
    ext p
    classical
    simp only [markedCells, Finset.mem_filter, marks_as_local_pattern]
    tauto

private theorem delay_sub {a : ℕ → ℝ} (h : a 0 = 0) (n : ℕ) :
    delay a n = a (n - 1) := by
  cases n <;> simp [delay, h]

private theorem delay_twice_sub {a : ℕ → ℝ} (h : a 0 = 0) (n : ℕ) :
    delay (delay a) n = a (n - 2) := by
  rcases n with _ | _ | k <;> simp [delay, h]

private theorem convolution_count_zero (a b : Neighborhood) :
    convolution (count a) (count b) 0 = 0 := by simp [convolution_zero, count_zero]

private def PBase := neighborhoodPattern .P
private def P1 := LocalPattern.forbid PBase (-1, 1)
private def PAfter1 := LocalPattern.require PBase (-1, 1)
private def P2 := LocalPattern.forbid PAfter1 (0, 1)
private def PAfter2 := LocalPattern.require PAfter1 (0, 1)
private def P3 := LocalPattern.forbid PAfter2 (-1, 2)
private def PAfter3 := LocalPattern.require PAfter2 (-1, 2)
private def P4 := LocalPattern.forbid PAfter3 (0, 2)
private def PAfter4 := LocalPattern.require PAfter3 (0, 2)
private def P5 := PAfter4

private def P1Removed : Shape37 := ∅
private def P1Piece1 : Piece :=
  ⟨.E, (-1, 0), .turnLeft,
    {(-1, 0)}, ∅⟩
private def P1Piece2 : Piece :=
  ⟨.H, (0, 0), .identity,
    {(0, 0)}, {(0, 1)}⟩

private theorem boundP1 (n : ℕ) :
    localCount P1 n ≤ convolution (count .E) (count .H) (n - 0) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan P1 P1Removed P1Piece1 P1Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound P1 P1Removed P1Piece1 P1Piece2 check k
    have removed : P1Removed.card = 0 := by decide
    rw [removed] at bound
    exact bound

private def P2Removed : Shape37 := ∅
private def P2Piece1 : Piece :=
  ⟨.Q, (-1, 0), .turnLeft,
    {(-1, 0), (-1, 1)}, ∅⟩
private def P2Piece2 : Piece :=
  ⟨.D, (0, 0), .swap,
    {(0, 0)}, ∅⟩

private theorem boundP2 (n : ℕ) :
    localCount P2 n ≤ convolution (count .Q) (count .D) (n - 0) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan P2 P2Removed P2Piece1 P2Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound P2 P2Removed P2Piece1 P2Piece2 check k
    have removed : P2Removed.card = 0 := by decide
    rw [removed] at bound
    exact bound

private def P3Removed : Shape37 := ∅
private def P3Piece1 : Piece :=
  ⟨.X, (-1, 0), .turnLeft,
    {(-1, 0), (-1, 1)}, ∅⟩
private def P3Piece2 : Piece :=
  ⟨.R, (0, 0), .swap,
    {(0, 0), (0, 1)}, {(0, 2)}⟩

private theorem boundP3 (n : ℕ) :
    localCount P3 n ≤ convolution (count .X) (count .R) (n - 0) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan P3 P3Removed P3Piece1 P3Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound P3 P3Removed P3Piece1 P3Piece2 check k
    have removed : P3Removed.card = 0 := by decide
    rw [removed] at bound
    exact bound

private def P4Removed : Shape37 := ∅
private def P4Piece1 : Piece :=
  ⟨.V, (-1, 0), .turnLeft,
    {(-1, 0), (-1, 1), (-1, 2)}, ∅⟩
private def P4Piece2 : Piece :=
  ⟨.Y, (0, 0), .swap,
    {(0, 0), (0, 1)}, ∅⟩

private theorem boundP4 (n : ℕ) :
    localCount P4 n ≤ convolution (count .V) (count .Y) (n - 0) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan P4 P4Removed P4Piece1 P4Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound P4 P4Removed P4Piece1 P4Piece2 check k
    have removed : P4Removed.card = 0 := by decide
    rw [removed] at bound
    exact bound

private def P5Removed : Shape37 := ∅
private def P5Piece1 : Piece :=
  ⟨.U, (-1, 2), .identity,
    {(-1, 2), (0, 2)}, {(-2, 2), (1, 2)}⟩
private def P5Piece2 : Piece :=
  ⟨.Y, (-1, 1), .swapNeg,
    {(-1, 0), (-1, 1)}, {(-2, 1)}⟩
private def P5Piece3 : Piece :=
  ⟨.Z, (0, 0), .swap,
    {(0, 0), (0, 1)}, {(1, 1)}⟩

private theorem boundP5 (n : ℕ) :
    localCount P5 n ≤ convolution (convolution (count .U) (count .Y)) (count .Z) (n - 0) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : ThreePiecePlan P5 P5Removed P5Piece1 P5Piece2 P5Piece3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := three_piece_bound P5 P5Removed P5Piece1 P5Piece2 P5Piece3 check k
    have removed : P5Removed.card = 0 := by decide
    rw [removed] at bound
    exact bound

private theorem splitP (n : ℕ) :
    count .P n = localCount P1 n + localCount P2 n + localCount P3 n + localCount P4 n + localCount P5 n := by
  have source : localCount PBase n = count .P n := localCount_neighborhood .P n
  have part1 : localCount PBase n =
      localCount P1 n + localCount PAfter1 n := localCount_split PBase (-1, 1) n
  have part2 : localCount PAfter1 n =
      localCount P2 n + localCount PAfter2 n := localCount_split PAfter1 (0, 1) n
  have part3 : localCount PAfter2 n =
      localCount P3 n + localCount PAfter3 n := localCount_split PAfter2 (-1, 2) n
  have part4 : localCount PAfter3 n =
      localCount P4 n + localCount P5 n := localCount_split PAfter3 (0, 2) n
  linarith

theorem count_P_le (n : ℕ) :
    count .P n ≤ convolution (count .E) (count .H) n +
      convolution (count .Q) (count .D) n +
      convolution (count .X) (count .R) n +
      convolution (count .V) (count .Y) n +
      convolution (convolution (count .U) (count .Y)) (count .Z) n := by
  rw [splitP]
  have hboundP1 := boundP1 n
  have hboundP2 := boundP2 n
  have hboundP3 := boundP3 n
  have hboundP4 := boundP4 n
  have hboundP5 := boundP5 n
  simp only [Nat.sub_zero] at hboundP1 hboundP2 hboundP3 hboundP4 hboundP5
  linarith

private def UBase := neighborhoodPattern .U
private def U1 := LocalPattern.forbid UBase (0, 1)
private def UAfter1 := LocalPattern.require UBase (0, 1)
private def U2 := LocalPattern.forbid UAfter1 (1, 1)
private def UAfter2 := LocalPattern.require UAfter1 (1, 1)
private def U3 := LocalPattern.forbid UAfter2 (0, 2)
private def UAfter3 := LocalPattern.require UAfter2 (0, 2)
private def U4 := LocalPattern.forbid UAfter3 (1, 2)
private def UAfter4 := LocalPattern.require UAfter3 (1, 2)
private def U5 := UAfter4

private def U1Removed : Shape37 := ∅
private def U1Piece1 : Piece :=
  ⟨.D, (0, 0), .turnLeft,
    {(0, 0)}, ∅⟩
private def U1Piece2 : Piece :=
  ⟨.H, (1, 0), .identity,
    {(1, 0)}, {(1, 1)}⟩

private theorem boundU1 (n : ℕ) :
    localCount U1 n ≤ convolution (count .D) (count .H) (n - 0) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan U1 U1Removed U1Piece1 U1Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound U1 U1Removed U1Piece1 U1Piece2 check k
    have removed : U1Removed.card = 0 := by decide
    rw [removed] at bound
    exact bound

private def U2Removed : Shape37 := ∅
private def U2Piece1 : Piece :=
  ⟨.S, (0, 0), .turnLeft,
    {(0, 0), (0, 1)}, ∅⟩
private def U2Piece2 : Piece :=
  ⟨.D, (1, 0), .swap,
    {(1, 0)}, ∅⟩

private theorem boundU2 (n : ℕ) :
    localCount U2 n ≤ convolution (count .S) (count .D) (n - 0) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan U2 U2Removed U2Piece1 U2Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound U2 U2Removed U2Piece1 U2Piece2 check k
    have removed : U2Removed.card = 0 := by decide
    rw [removed] at bound
    exact bound

private def U3Removed : Shape37 := ∅
private def U3Piece1 : Piece :=
  ⟨.Y, (0, 0), .turnLeft,
    {(0, 0), (0, 1)}, ∅⟩
private def U3Piece2 : Piece :=
  ⟨.R, (1, 0), .swap,
    {(1, 0), (1, 1)}, {(1, 2)}⟩

private theorem boundU3 (n : ℕ) :
    localCount U3 n ≤ convolution (count .Y) (count .R) (n - 0) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan U3 U3Removed U3Piece1 U3Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound U3 U3Removed U3Piece1 U3Piece2 check k
    have removed : U3Removed.card = 0 := by decide
    rw [removed] at bound
    exact bound

private def U4Removed : Shape37 := ∅
private def U4Piece1 : Piece :=
  ⟨.W, (0, 0), .turnLeft,
    {(0, 0), (0, 1), (0, 2)}, ∅⟩
private def U4Piece2 : Piece :=
  ⟨.Y, (1, 0), .swap,
    {(1, 0), (1, 1)}, ∅⟩

private theorem boundU4 (n : ℕ) :
    localCount U4 n ≤ convolution (count .W) (count .Y) (n - 0) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan U4 U4Removed U4Piece1 U4Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound U4 U4Removed U4Piece1 U4Piece2 check k
    have removed : U4Removed.card = 0 := by decide
    rw [removed] at bound
    exact bound

private def U5Removed : Shape37 := ∅
private def U5Piece1 : Piece :=
  ⟨.U, (0, 2), .identity,
    {(0, 2), (1, 2)}, {(-1, 2), (2, 2)}⟩
private def U5Piece2 : Piece :=
  ⟨.Z, (0, 0), .turnLeft,
    {(0, 0), (0, 1)}, {(-1, 1)}⟩
private def U5Piece3 : Piece :=
  ⟨.Z, (1, 0), .swap,
    {(1, 0), (1, 1)}, {(2, 1)}⟩

private theorem boundU5 (n : ℕ) :
    localCount U5 n ≤ convolution (convolution (count .U) (count .Z)) (count .Z) (n - 0) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : ThreePiecePlan U5 U5Removed U5Piece1 U5Piece2 U5Piece3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := three_piece_bound U5 U5Removed U5Piece1 U5Piece2 U5Piece3 check k
    have removed : U5Removed.card = 0 := by decide
    rw [removed] at bound
    exact bound

private theorem splitU (n : ℕ) :
    count .U n = localCount U1 n + localCount U2 n + localCount U3 n + localCount U4 n + localCount U5 n := by
  have source : localCount UBase n = count .U n := localCount_neighborhood .U n
  have part1 : localCount UBase n =
      localCount U1 n + localCount UAfter1 n := localCount_split UBase (0, 1) n
  have part2 : localCount UAfter1 n =
      localCount U2 n + localCount UAfter2 n := localCount_split UAfter1 (1, 1) n
  have part3 : localCount UAfter2 n =
      localCount U3 n + localCount UAfter3 n := localCount_split UAfter2 (0, 2) n
  have part4 : localCount UAfter3 n =
      localCount U4 n + localCount U5 n := localCount_split UAfter3 (1, 2) n
  linarith

theorem count_U_le (n : ℕ) :
    count .U n ≤ convolution (count .D) (count .H) n +
      convolution (count .S) (count .D) n +
      convolution (count .Y) (count .R) n +
      convolution (count .W) (count .Y) n +
      convolution (convolution (count .U) (count .Z)) (count .Z) n := by
  rw [splitU]
  have hboundU1 := boundU1 n
  have hboundU2 := boundU2 n
  have hboundU3 := boundU3 n
  have hboundU4 := boundU4 n
  have hboundU5 := boundU5 n
  simp only [Nat.sub_zero] at hboundU1 hboundU2 hboundU3 hboundU4 hboundU5
  linarith

private def QBase := neighborhoodPattern .Q
private def Q1 := LocalPattern.forbid QBase (0, 1)
private def QAfter1 := LocalPattern.require QBase (0, 1)
private def Q2 := LocalPattern.forbid QAfter1 (1, 1)
private def QAfter2 := LocalPattern.require QAfter1 (1, 1)
private def Q3 := LocalPattern.forbid QAfter2 (2, 0)
private def QAfter3 := LocalPattern.require QAfter2 (2, 0)
private def Q4 := LocalPattern.forbid QAfter3 (2, 1)
private def QAfter4 := LocalPattern.require QAfter3 (2, 1)
private def Q5 := QAfter4

private def Q1Removed : Shape37 := {(0, 0)}
private def Q1Piece1 : Piece :=
  ⟨.G, (1, 0), .swap,
    {(1, 0)}, ∅⟩

private theorem boundQ1 (n : ℕ) :
    localCount Q1 n ≤ count .G (n - 1) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero]
  | succ k =>
    have check : OnePiecePlan Q1 Q1Removed Q1Piece1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    have bound := one_piece_bound Q1 Q1Removed Q1Piece1 check k
    have removed : Q1Removed.card = 1 := by decide
    rw [removed] at bound
    exact bound

private def Q2Removed : Shape37 := {(0, 0)}
private def Q2Piece1 : Piece :=
  ⟨.G, (0, 1), .mirrorX,
    {(0, 1)}, ∅⟩
private def Q2Piece2 : Piece :=
  ⟨.E, (1, 0), .turnRight,
    {(1, 0)}, ∅⟩

private theorem boundQ2 (n : ℕ) :
    localCount Q2 n ≤ convolution (count .G) (count .E) (n - 1) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan Q2 Q2Removed Q2Piece1 Q2Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound Q2 Q2Removed Q2Piece1 Q2Piece2 check k
    have removed : Q2Removed.card = 1 := by decide
    rw [removed] at bound
    exact bound

private def Q3Removed : Shape37 := {(0, 0), (1, 0)}
private def Q3Piece1 : Piece :=
  ⟨.U, (0, 1), .identity,
    {(0, 1), (1, 1)}, ∅⟩

private theorem boundQ3 (n : ℕ) :
    localCount Q3 n ≤ count .U (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero]
  | succ k =>
    have check : OnePiecePlan Q3 Q3Removed Q3Piece1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    have bound := one_piece_bound Q3 Q3Removed Q3Piece1 check k
    have removed : Q3Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private def Q4Removed : Shape37 := {(0, 0), (1, 0)}
private def Q4Piece1 : Piece :=
  ⟨.T, (1, 1), .mirrorX,
    {(0, 1), (1, 1)}, ∅⟩
private def Q4Piece2 : Piece :=
  ⟨.G, (2, 0), .turnRight,
    {(2, 0)}, ∅⟩

private theorem boundQ4 (n : ℕ) :
    localCount Q4 n ≤ convolution (count .T) (count .G) (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan Q4 Q4Removed Q4Piece1 Q4Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound Q4 Q4Removed Q4Piece1 Q4Piece2 check k
    have removed : Q4Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private def Q5Removed : Shape37 := {(0, 0), (1, 0)}
private def Q5Piece1 : Piece :=
  ⟨.R, (1, 1), .mirrorX,
    {(0, 1), (1, 1)}, {(1, 2)}⟩
private def Q5Piece2 : Piece :=
  ⟨.U, (2, 0), .swap,
    {(2, 0), (2, 1)}, {(2, 2)}⟩

private theorem boundQ5 (n : ℕ) :
    localCount Q5 n ≤ convolution (count .R) (count .U) (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan Q5 Q5Removed Q5Piece1 Q5Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound Q5 Q5Removed Q5Piece1 Q5Piece2 check k
    have removed : Q5Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private theorem splitQ (n : ℕ) :
    count .Q n = localCount Q1 n + localCount Q2 n + localCount Q3 n + localCount Q4 n + localCount Q5 n := by
  have source : localCount QBase n = count .Q n := localCount_neighborhood .Q n
  have part1 : localCount QBase n =
      localCount Q1 n + localCount QAfter1 n := localCount_split QBase (0, 1) n
  have part2 : localCount QAfter1 n =
      localCount Q2 n + localCount QAfter2 n := localCount_split QAfter1 (1, 1) n
  have part3 : localCount QAfter2 n =
      localCount Q3 n + localCount QAfter3 n := localCount_split QAfter2 (2, 0) n
  have part4 : localCount QAfter3 n =
      localCount Q4 n + localCount Q5 n := localCount_split QAfter3 (2, 1) n
  linarith

theorem count_Q_le (n : ℕ) :
    count .Q n ≤ delay (count .G) n +
      delay (convolution (count .G) (count .E)) n +
      delay (delay (count .U)) n +
      delay (delay (convolution (count .T) (count .G))) n +
      delay (delay (convolution (count .R) (count .U))) n := by
  rw [splitQ]
  simp only [delay_sub (convolution_count_zero _ _), delay_sub (count_zero _), delay_twice_sub (convolution_count_zero _ _), delay_twice_sub (count_zero _)]
  have hboundQ1 := boundQ1 n
  have hboundQ2 := boundQ2 n
  have hboundQ3 := boundQ3 n
  have hboundQ4 := boundQ4 n
  have hboundQ5 := boundQ5 n
  linarith

private def SBase := neighborhoodPattern .S
private def S1 := LocalPattern.forbid SBase (0, 1)
private def SAfter1 := LocalPattern.require SBase (0, 1)
private def S2 := LocalPattern.forbid SAfter1 (1, 1)
private def SAfter2 := LocalPattern.require SAfter1 (1, 1)
private def S3 := LocalPattern.forbid SAfter2 (2, 0)
private def SAfter3 := LocalPattern.require SAfter2 (2, 0)
private def S4 := LocalPattern.forbid SAfter3 (2, 1)
private def SAfter4 := LocalPattern.require SAfter3 (2, 1)
private def S5 := SAfter4

private def S1Removed : Shape37 := {(0, 0)}
private def S1Piece1 : Piece :=
  ⟨.G, (1, 0), .swap,
    {(1, 0)}, ∅⟩

private theorem boundS1 (n : ℕ) :
    localCount S1 n ≤ count .G (n - 1) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero]
  | succ k =>
    have check : OnePiecePlan S1 S1Removed S1Piece1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    have bound := one_piece_bound S1 S1Removed S1Piece1 check k
    have removed : S1Removed.card = 1 := by decide
    rw [removed] at bound
    exact bound

private def S2Removed : Shape37 := {(0, 0)}
private def S2Piece1 : Piece :=
  ⟨.E, (0, 1), .identity,
    {(0, 1)}, ∅⟩
private def S2Piece2 : Piece :=
  ⟨.E, (1, 0), .turnRight,
    {(1, 0)}, ∅⟩

private theorem boundS2 (n : ℕ) :
    localCount S2 n ≤ convolution (count .E) (count .E) (n - 1) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan S2 S2Removed S2Piece1 S2Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound S2 S2Removed S2Piece1 S2Piece2 check k
    have removed : S2Removed.card = 1 := by decide
    rw [removed] at bound
    exact bound

private def S3Removed : Shape37 := {(0, 0), (1, 0)}
private def S3Piece1 : Piece :=
  ⟨.T, (0, 1), .identity,
    {(0, 1), (1, 1)}, ∅⟩

private theorem boundS3 (n : ℕ) :
    localCount S3 n ≤ count .T (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero]
  | succ k =>
    have check : OnePiecePlan S3 S3Removed S3Piece1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    have bound := one_piece_bound S3 S3Removed S3Piece1 check k
    have removed : S3Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private def S4Removed : Shape37 := {(0, 0), (1, 0)}
private def S4Piece1 : Piece :=
  ⟨.X, (0, 1), .identity,
    {(0, 1), (1, 1)}, ∅⟩
private def S4Piece2 : Piece :=
  ⟨.G, (2, 0), .turnRight,
    {(2, 0)}, ∅⟩

private theorem boundS4 (n : ℕ) :
    localCount S4 n ≤ convolution (count .X) (count .G) (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan S4 S4Removed S4Piece1 S4Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound S4 S4Removed S4Piece1 S4Piece2 check k
    have removed : S4Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private def S5Removed : Shape37 := {(0, 0), (1, 0)}
private def S5Piece1 : Piece :=
  ⟨.Y, (1, 1), .mirrorX,
    {(0, 1), (1, 1)}, {(1, 2)}⟩
private def S5Piece2 : Piece :=
  ⟨.U, (2, 0), .swap,
    {(2, 0), (2, 1)}, {(2, 2)}⟩

private theorem boundS5 (n : ℕ) :
    localCount S5 n ≤ convolution (count .Y) (count .U) (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan S5 S5Removed S5Piece1 S5Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound S5 S5Removed S5Piece1 S5Piece2 check k
    have removed : S5Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private theorem splitS (n : ℕ) :
    count .S n = localCount S1 n + localCount S2 n + localCount S3 n + localCount S4 n + localCount S5 n := by
  have source : localCount SBase n = count .S n := localCount_neighborhood .S n
  have part1 : localCount SBase n =
      localCount S1 n + localCount SAfter1 n := localCount_split SBase (0, 1) n
  have part2 : localCount SAfter1 n =
      localCount S2 n + localCount SAfter2 n := localCount_split SAfter1 (1, 1) n
  have part3 : localCount SAfter2 n =
      localCount S3 n + localCount SAfter3 n := localCount_split SAfter2 (2, 0) n
  have part4 : localCount SAfter3 n =
      localCount S4 n + localCount S5 n := localCount_split SAfter3 (2, 1) n
  linarith

theorem count_S_le (n : ℕ) :
    count .S n ≤ delay (count .G) n +
      delay (convolution (count .E) (count .E)) n +
      delay (delay (count .T)) n +
      delay (delay (convolution (count .X) (count .G))) n +
      delay (delay (convolution (count .Y) (count .U))) n := by
  rw [splitS]
  simp only [delay_sub (convolution_count_zero _ _), delay_sub (count_zero _), delay_twice_sub (convolution_count_zero _ _), delay_twice_sub (count_zero _)]
  have hboundS1 := boundS1 n
  have hboundS2 := boundS2 n
  have hboundS3 := boundS3 n
  have hboundS4 := boundS4 n
  have hboundS5 := boundS5 n
  linarith

private def VBase := neighborhoodPattern .V
private def V1 := LocalPattern.forbid VBase (0, 1)
private def VAfter1 := LocalPattern.require VBase (0, 1)
private def V2 := LocalPattern.forbid VAfter1 (1, 1)
private def VAfter2 := LocalPattern.require VAfter1 (1, 1)
private def V3 := LocalPattern.forbid VAfter2 (2, 1)
private def VAfter3 := LocalPattern.require VAfter2 (2, 1)
private def V4 := VAfter3

private def V1Removed : Shape37 := {(0, 0)}
private def V1Piece1 : Piece :=
  ⟨.S, (1, 0), .identity,
    {(1, 0), (2, 0)}, ∅⟩

private theorem boundV1 (n : ℕ) :
    localCount V1 n ≤ count .S (n - 1) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero]
  | succ k =>
    have check : OnePiecePlan V1 V1Removed V1Piece1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    have bound := one_piece_bound V1 V1Removed V1Piece1 check k
    have removed : V1Removed.card = 1 := by decide
    rw [removed] at bound
    exact bound

private def V2Removed : Shape37 := {(0, 0), (1, 0)}
private def V2Piece1 : Piece :=
  ⟨.G, (0, 1), .mirrorX,
    {(0, 1)}, ∅⟩
private def V2Piece2 : Piece :=
  ⟨.G, (2, 0), .swap,
    {(2, 0)}, ∅⟩

private theorem boundV2 (n : ℕ) :
    localCount V2 n ≤ convolution (count .G) (count .G) (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan V2 V2Removed V2Piece1 V2Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound V2 V2Removed V2Piece1 V2Piece2 check k
    have removed : V2Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private def V3Removed : Shape37 := {(0, 0), (1, 0)}
private def V3Piece1 : Piece :=
  ⟨.T, (1, 1), .mirrorX,
    {(0, 1), (1, 1)}, ∅⟩
private def V3Piece2 : Piece :=
  ⟨.E, (2, 0), .turnRight,
    {(2, 0)}, ∅⟩

private theorem boundV3 (n : ℕ) :
    localCount V3 n ≤ convolution (count .T) (count .E) (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan V3 V3Removed V3Piece1 V3Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound V3 V3Removed V3Piece1 V3Piece2 check k
    have removed : V3Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private def V4Removed : Shape37 := {(0, 0), (1, 0)}
private def V4Piece1 : Piece :=
  ⟨.R, (1, 1), .mirrorX,
    {(0, 1), (1, 1)}, {(1, 2)}⟩
private def V4Piece2 : Piece :=
  ⟨.T, (2, 0), .swap,
    {(2, 0), (2, 1)}, {(2, 2)}⟩

private theorem boundV4 (n : ℕ) :
    localCount V4 n ≤ convolution (count .R) (count .T) (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan V4 V4Removed V4Piece1 V4Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound V4 V4Removed V4Piece1 V4Piece2 check k
    have removed : V4Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private theorem splitV (n : ℕ) :
    count .V n = localCount V1 n + localCount V2 n + localCount V3 n + localCount V4 n := by
  have source : localCount VBase n = count .V n := localCount_neighborhood .V n
  have part1 : localCount VBase n =
      localCount V1 n + localCount VAfter1 n := localCount_split VBase (0, 1) n
  have part2 : localCount VAfter1 n =
      localCount V2 n + localCount VAfter2 n := localCount_split VAfter1 (1, 1) n
  have part3 : localCount VAfter2 n =
      localCount V3 n + localCount V4 n := localCount_split VAfter2 (2, 1) n
  linarith

theorem count_V_le (n : ℕ) :
    count .V n ≤ delay (count .S) n +
      delay (delay (convolution (count .G) (count .G))) n +
      delay (delay (convolution (count .T) (count .E))) n +
      delay (delay (convolution (count .R) (count .T))) n := by
  rw [splitV]
  simp only [delay_sub (count_zero _), delay_twice_sub (convolution_count_zero _ _)]
  have hboundV1 := boundV1 n
  have hboundV2 := boundV2 n
  have hboundV3 := boundV3 n
  have hboundV4 := boundV4 n
  linarith

private def WBase := neighborhoodPattern .W
private def W1 := LocalPattern.forbid WBase (0, 1)
private def WAfter1 := LocalPattern.require WBase (0, 1)
private def W2 := LocalPattern.forbid WAfter1 (1, 1)
private def WAfter2 := LocalPattern.require WAfter1 (1, 1)
private def W3 := LocalPattern.forbid WAfter2 (2, 1)
private def WAfter3 := LocalPattern.require WAfter2 (2, 1)
private def W4 := WAfter3

private def W1Removed : Shape37 := {(0, 0)}
private def W1Piece1 : Piece :=
  ⟨.S, (1, 0), .identity,
    {(1, 0), (2, 0)}, ∅⟩

private theorem boundW1 (n : ℕ) :
    localCount W1 n ≤ count .S (n - 1) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero]
  | succ k =>
    have check : OnePiecePlan W1 W1Removed W1Piece1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    have bound := one_piece_bound W1 W1Removed W1Piece1 check k
    have removed : W1Removed.card = 1 := by decide
    rw [removed] at bound
    exact bound

private def W2Removed : Shape37 := {(0, 0), (1, 0)}
private def W2Piece1 : Piece :=
  ⟨.E, (0, 1), .identity,
    {(0, 1)}, ∅⟩
private def W2Piece2 : Piece :=
  ⟨.G, (2, 0), .swap,
    {(2, 0)}, ∅⟩

private theorem boundW2 (n : ℕ) :
    localCount W2 n ≤ convolution (count .E) (count .G) (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan W2 W2Removed W2Piece1 W2Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound W2 W2Removed W2Piece1 W2Piece2 check k
    have removed : W2Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private def W3Removed : Shape37 := {(0, 0), (1, 0)}
private def W3Piece1 : Piece :=
  ⟨.X, (0, 1), .identity,
    {(0, 1), (1, 1)}, ∅⟩
private def W3Piece2 : Piece :=
  ⟨.E, (2, 0), .turnRight,
    {(2, 0)}, ∅⟩

private theorem boundW3 (n : ℕ) :
    localCount W3 n ≤ convolution (count .X) (count .E) (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan W3 W3Removed W3Piece1 W3Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound W3 W3Removed W3Piece1 W3Piece2 check k
    have removed : W3Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private def W4Removed : Shape37 := {(0, 0), (1, 0)}
private def W4Piece1 : Piece :=
  ⟨.Y, (1, 1), .mirrorX,
    {(0, 1), (1, 1)}, {(1, 2)}⟩
private def W4Piece2 : Piece :=
  ⟨.T, (2, 0), .swap,
    {(2, 0), (2, 1)}, {(2, 2)}⟩

private theorem boundW4 (n : ℕ) :
    localCount W4 n ≤ convolution (count .Y) (count .T) (n - 2) := by
  cases n with
  | zero => simp [localCount, markedCount, count_zero, convolution_zero]
  | succ k =>
    have check : TwoPiecePlan W4 W4Removed W4Piece1 W4Piece2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    have bound := two_piece_bound W4 W4Removed W4Piece1 W4Piece2 check k
    have removed : W4Removed.card = 2 := by decide
    rw [removed] at bound
    exact bound

private theorem splitW (n : ℕ) :
    count .W n = localCount W1 n + localCount W2 n + localCount W3 n + localCount W4 n := by
  have source : localCount WBase n = count .W n := localCount_neighborhood .W n
  have part1 : localCount WBase n =
      localCount W1 n + localCount WAfter1 n := localCount_split WBase (0, 1) n
  have part2 : localCount WAfter1 n =
      localCount W2 n + localCount WAfter2 n := localCount_split WAfter1 (1, 1) n
  have part3 : localCount WAfter2 n =
      localCount W3 n + localCount W4 n := localCount_split WAfter2 (2, 1) n
  linarith

theorem count_W_le (n : ℕ) :
    count .W n ≤ delay (count .S) n +
      delay (delay (convolution (count .E) (count .G))) n +
      delay (delay (convolution (count .X) (count .E))) n +
      delay (delay (convolution (count .Y) (count .T))) n := by
  rw [splitW]
  simp only [delay_sub (count_zero _), delay_twice_sub (convolution_count_zero _ _)]
  have hboundW1 := boundW1 n
  have hboundW2 := boundW2 n
  have hboundW3 := boundW3 n
  have hboundW4 := boundW4 n
  linarith

theorem remaining_bui_inequalities : RemainingBuiInequalities where
  P := count_P_le
  Q := count_Q_le
  S := count_S_le
  U := count_U_le
  V := count_V_le
  W := count_W_le

theorem klarner_convolution_bound : FixedPolyominoGrowthBound :=
  target_of_geometric_inequalities remaining_bui_inequalities

end Klarner
