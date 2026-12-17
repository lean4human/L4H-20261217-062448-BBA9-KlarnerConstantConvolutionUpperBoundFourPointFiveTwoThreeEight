import KlarnerProof.GridSymmetry

namespace Klarner

structure LocalPattern where
  occupied : Shape37
  empty : Shape37

def LocalPattern.matches (pattern : LocalPattern) (s : Shape37) : Prop :=
  pattern.occupied ⊆ s ∧ ∀ cell ∈ pattern.empty, cell ∉ s

def neighborhoodPattern : Neighborhood → LocalPattern
  | .C => ⟨{(0, 0)}, {(-1, -1), (-1, 0), (-1, 1), (0, -1), (1, -1), (1, 0), (1, 1)}⟩
  | .D => ⟨{(0, 0)}, {(-1, -1), (-1, 0), (-1, 1), (0, -1), (1, -1), (1, 0)}⟩
  | .E => ⟨{(0, 0)}, {(-1, -1), (-1, 0), (0, -1), (1, -1), (1, 0)}⟩
  | .F => ⟨{(0, 0)}, {(-1, -1), (0, -1), (1, -1)}⟩
  | .G => ⟨{(0, 0)}, {(-1, -1), (-1, 0), (0, -1), (1, -1)}⟩
  | .H => ⟨{(0, 0)}, {(-1, -1), (-1, 0), (-1, 1), (0, -1), (1, -1)}⟩
  | .P => ⟨{(-1, 0), (0, 0)}, {(-1, -1), (0, -1), (1, -1)}⟩
  | .Q => ⟨{(0, 0), (1, 0)}, {(-1, -1), (-1, 0), (0, -1), (1, -1)}⟩
  | .R => ⟨{(0, 0), (1, 0)}, {(-1, -1), (-1, 0), (-1, 1), (0, -1), (1, -1), (2, -1)}⟩
  | .S => ⟨{(0, 0), (1, 0)}, {(-1, -1), (-1, 0), (-1, 1), (0, -1), (1, -1)}⟩
  | .T => ⟨{(0, 0), (1, 0)}, {(-1, -1), (-1, 0), (0, -1), (1, -1), (2, -1)}⟩
  | .U => ⟨{(0, 0), (1, 0)}, {(-1, -1), (0, -1), (1, -1), (2, -1)}⟩
  | .V => ⟨{(0, 0), (1, 0), (2, 0)}, {(-1, -1), (-1, 0), (0, -1), (1, -1), (2, -1)}⟩
  | .W => ⟨{(0, 0), (1, 0), (2, 0)}, {(-1, -1), (-1, 0), (-1, 1), (0, -1), (1, -1), (2, -1)}⟩
  | .X => ⟨{(0, 0), (1, 0)}, {(-1, -1), (-1, 0), (0, -1), (1, -1), (2, -1), (2, 0)}⟩
  | .Y => ⟨{(0, 0), (1, 0)}, {(-1, -1), (-1, 0), (-1, 1), (0, -1), (1, -1), (2, -1), (2, 0)}⟩
  | .Z => ⟨{(0, 0), (1, 0)}, {(-1, -1), (-1, 0), (-1, 1), (0, -1), (1, -1), (2, -1), (2, 0), (2, 1)}⟩

theorem move37_origin (p : Cell37) : move37 p (0, 0) = p := by
  apply Prod.ext <;> simp [move37]

theorem move37_neg (p : Cell37) (u : Cell37) : move37 (-p.1, -p.2) (move37 p u) = u := by
  apply Prod.ext <;> simp only [move37] <;> omega

theorem mem_relativeShape (s : Shape37) (p u : Cell37) :
    u ∈ relativeShape s p ↔ move37 p u ∈ s := by
  conv_lhs => rw [← move37_neg p u]
  exact move37_mem_translate _ _ _

theorem relativeShape_restore (s : Shape37) (p : Cell37) :
    translate37 p (relativeShape s p) = s := by
  unfold relativeShape
  rw [offsets_translate]
  have hd : move37 p (-p.1, -p.2) = (0,0) := by
    apply Prod.ext <;> simp only [move37] <;> omega
  rw [hd]
  unfold translate37
  have h : move37 (0, 0) = id := by
    funext x
    apply Prod.ext <;> simp [move37]
  rw [h, Finset.image_id]

theorem mem_relativeShape_origin (s : Shape37) (p : Cell37) :
    (0,0) ∈ relativeShape s p ↔ p ∈ s := by
  rw [mem_relativeShape, move37_origin]

theorem marks_as_local_pattern (kind : Neighborhood) (s : Shape37) (p : Cell37) :
    (neighborhoodPattern kind).matches (relativeShape s p) ↔
      p ∈ s ∧ neighborhoodMark kind s p := by
  cases kind <;>
    simp only [LocalPattern.matches, neighborhoodPattern, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, mem_relativeShape, move37, zero_add, sub_eq_add_neg,
      neighborhoodMark, isEMark, isFMark, isGMark, isHMark, isQMark, isTMark, isRMark,
      isYMark, west, east, northWest, northEast, eastTwo, southEastTwo, northEastTwo] <;>
    simp only [add_comm] <;> tauto

theorem neighborhoodMark_keeps_translation (kind : Neighborhood) (d : Cell37)
    (s : Shape37) (p : Cell37) (hp : p ∈ s) (mark : neighborhoodMark kind s p) :
    neighborhoodMark kind (translate37 d s) (move37 d p) := by
  have h := (marks_as_local_pattern kind s p).mpr ⟨hp, mark⟩
  rw [← relativeShape_translate d s p] at h
  exact ((marks_as_local_pattern kind (translate37 d s) (move37 d p)).mp h).2

end Klarner
