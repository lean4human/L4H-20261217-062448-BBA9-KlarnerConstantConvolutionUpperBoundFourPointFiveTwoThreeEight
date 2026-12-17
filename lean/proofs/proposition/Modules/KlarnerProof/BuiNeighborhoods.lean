import KlarnerProof.BuiGeneratingBound
import KlarnerProof.ShapeGrowth

/- The marked neighborhoods follow the diagrams on page 15 of Vuong Bui,
arXiv:2511.00461v2. -/

namespace Klarner

def west (p : Cell37) : Cell37 := (p.1 - 1, p.2)
def east (p : Cell37) : Cell37 := (p.1 + 1, p.2)
def north (p : Cell37) : Cell37 := (p.1, p.2 + 1)
def northWest (p : Cell37) : Cell37 := (p.1 - 1, p.2 + 1)
def northEast (p : Cell37) : Cell37 := (p.1 + 1, p.2 + 1)
def eastTwo (p : Cell37) : Cell37 := (p.1 + 2, p.2)
def southEastTwo (p : Cell37) : Cell37 := (p.1 + 2, p.2 - 1)
def northEastTwo (p : Cell37) : Cell37 := (p.1 + 2, p.2 + 1)

def isEMark (s : Shape37) (p : Cell37) : Prop :=
  isGMark s p ∧ east p ∉ s

def isHMark (s : Shape37) (p : Cell37) : Prop :=
  isGMark s p ∧ northWest p ∉ s

def isQMark (s : Shape37) (p : Cell37) : Prop :=
  isGMark s p ∧ east p ∈ s

def isTMark (s : Shape37) (p : Cell37) : Prop :=
  isQMark s p ∧ southEastTwo p ∉ s

def isRMark (s : Shape37) (p : Cell37) : Prop :=
  isTMark s p ∧ northWest p ∉ s

def isYMark (s : Shape37) (p : Cell37) : Prop :=
  isRMark s p ∧ eastTwo p ∉ s

/-- The chosen anchor is the leftmost required cell, except for P,
where it is the right cell of the marked pair as in the split of F. -/
def neighborhoodMark : Neighborhood → Shape37 → Cell37 → Prop
  | .C => fun s p => isEMark s p ∧ northWest p ∉ s ∧ northEast p ∉ s
  | .D => fun s p => isHMark s p ∧ east p ∉ s
  | .E => isEMark
  | .F => isFMark
  | .G => isGMark
  | .H => isHMark
  | .P => fun s p => isFMark s p ∧ west p ∈ s
  | .Q => isQMark
  | .R => isRMark
  | .S => fun s p => isHMark s p ∧ east p ∈ s
  | .T => isTMark
  | .U => fun s p => isFMark s p ∧ southEastTwo p ∉ s ∧ east p ∈ s
  | .V => fun s p => isTMark s p ∧ eastTwo p ∈ s
  | .W => fun s p => isRMark s p ∧ eastTwo p ∈ s
  | .X => fun s p => isTMark s p ∧ eastTwo p ∉ s
  | .Y => isYMark
  | .Z => fun s p => isYMark s p ∧ northEastTwo p ∉ s

noncomputable def count (kind : Neighborhood) : ℕ → ℝ :=
  markedCount (neighborhoodMark kind)

theorem count_G : count .G = gMarkCount := rfl

theorem count_nonneg (kind : Neighborhood) (n : ℕ) : 0 ≤ count kind n := by
  unfold count markedCount
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem count_zero (kind : Neighborhood) : count kind 0 = 0 := by
  simp [count, markedCount]

theorem count_F (n : ℕ) : count .F n = count .G n + count .P n :=
  f_markedCount_partition n

theorem count_G_split (n : ℕ) : count .G n = count .E n + count .Q n :=
  g_markedCount_partition n

theorem count_H (n : ℕ) : count .H n = count .D n + count .S n :=
  markedCount_split isHMark east n

theorem count_R (n : ℕ) : count .R n = count .Y n + count .W n :=
  markedCount_split isRMark eastTwo n

theorem count_T (n : ℕ) : count .T n = count .X n + count .V n :=
  markedCount_split isTMark eastTwo n

def startsAtOne : Neighborhood → ℝ
  | .C | .D | .E | .F | .G | .H => 1
  | _ => 0

theorem count_one (kind : Neighborhood) : count kind 1 = startsAtOne kind := by
  classical
  let cell : Cell37 := (0, 0)
  let s : Shape37 := {cell}
  have reduced : count kind 1 = ((markedCells (neighborhoodMark kind) s).card : ℝ) := by
    simp [count, markedCount, fixed37, s, cell]
  rw [reduced]
  have partition : markedCells (neighborhoodMark kind) s =
      if neighborhoodMark kind s cell then s else ∅ := by
    ext p
    by_cases h : neighborhoodMark kind s cell
    · simp only [h, ite_true, markedCells, Finset.mem_filter]
      exact ⟨And.left, fun hp => ⟨hp, by rwa [Finset.mem_singleton.mp hp]⟩⟩
    · simp only [h, ite_false, markedCells, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hp, hmark⟩
      rw [Finset.mem_singleton.mp hp] at hmark
      exact h hmark
  rw [partition]
  cases kind <;>
    norm_num [s, cell, neighborhoodMark, startsAtOne,
      isEMark, isFMark, isGMark, isHMark, isQMark, isTMark, isRMark, isYMark,
      west, east, northWest, northEast, eastTwo, southEastTwo, northEastTwo]

end Klarner
