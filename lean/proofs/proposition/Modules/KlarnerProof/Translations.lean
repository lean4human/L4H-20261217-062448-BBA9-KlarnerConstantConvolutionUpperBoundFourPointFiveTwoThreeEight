import KlarnerProof.NeighborhoodG

namespace Klarner

theorem move37_injective (d : Cell37) : Function.Injective (move37 d) := by
  intro a b h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    simp only [move37] at hx
    omega
  · have hy := congrArg Prod.snd h
    simp only [move37] at hy
    omega

theorem move37_mem_translate (d p : Cell37) (s : Shape37) :
    move37 d p ∈ translate37 d s ↔ p ∈ s := by
  unfold translate37
  constructor
  · intro h
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp h
    rwa [move37_injective d hqp] at hq
  · exact Finset.mem_image_of_mem _

theorem relative_cell_move37 (d p : Cell37) (i j : ℤ) :
    ((move37 d p).1 + i, (move37 d p).2 + j) =
      move37 d (p.1 + i, p.2 + j) := by
  apply Prod.ext <;> simp only [move37] <;> omega

theorem relative_cell_mem_translate (d p : Cell37) (i j : ℤ) (s : Shape37) :
    ((move37 d p).1 + i, (move37 d p).2 + j) ∈ translate37 d s ↔
      (p.1 + i, p.2 + j) ∈ s := by
  rw [relative_cell_move37, move37_mem_translate]

theorem isGMark_translate (d p : Cell37) (s : Shape37) :
    isGMark (translate37 d s) (move37 d p) ↔ isGMark s p := by
  have left : ((move37 d p).1 - 1, (move37 d p).2) ∈ translate37 d s ↔
      (p.1 - 1, p.2) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p (-1) 0 s
  have belowLeft : ((move37 d p).1 - 1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1 - 1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p (-1) (-1) s
  have below : ((move37 d p).1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p 0 (-1) s
  have belowRight : ((move37 d p).1 + 1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1 + 1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p 1 (-1) s
  simp only [isGMark, isFMark, left, belowLeft, below, belowRight]

theorem markedCells_translate (criterion : Shape37 → Cell37 → Prop)
    (invariant : ∀ d s p, criterion (translate37 d s) (move37 d p) ↔ criterion s p)
    (d : Cell37) (s : Shape37) :
    markedCells criterion (translate37 d s) = translate37 d (markedCells criterion s) := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨hqShape, hCriterion⟩ := Finset.mem_filter.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqShape
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, (invariant d s p).mp hCriterion⟩, rfl⟩
  · intro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpShape, hCriterion⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(move37_mem_translate d p s).mpr hpShape, (invariant d s p).mpr hCriterion⟩

theorem gMarks_card_norm (s : Shape37) :
    (gMarks (norm37 s)).card = (gMarks s).card := by
  unfold gMarks norm37
  rw [markedCells_translate isGMark (fun d t p => isGMark_translate d p t)]
  exact Finset.card_image_of_injective _ (move37_injective _)

end Klarner
