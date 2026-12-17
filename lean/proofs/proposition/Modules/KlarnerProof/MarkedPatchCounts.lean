import KlarnerProof.MarkedLeafCounts

namespace Klarner

theorem move37_associate (d p v : Cell37) :
    move37 d (move37 p v) = move37 (move37 d p) v := by
  apply Prod.ext <;> simp only [move37] <;> omega

theorem offsets_translate (d p : Cell37) (offsets : Shape37) :
    translate37 d (translate37 p offsets) = translate37 (move37 d p) offsets := by
  unfold translate37
  rw [Finset.image_image]
  exact congrArg (fun f : Cell37 → Cell37 => offsets.image f)
    (funext (move37_associate d p))

theorem markedCount_delete_patch_le (source dest : Shape37 → Cell37 → Prop)
    (offsets : Shape37) (v : Cell37) (k : ℕ)
    (deletion : ∀ s ∈ fixed37 (k + offsets.card), ∀ p ∈ s, source s p →
      let removed := translate37 p offsets
      let t := s \ removed
      removed ⊆ s ∧ move37 p v ∈ t ∧ dest t (move37 p v) ∧ Grows {move37 p v} t)
    (invariant : ∀ d s p, dest s p → dest (translate37 d s) (move37 d p)) :
    markedCount source (k + offsets.card + 1) ≤ markedCount dest (k + 1) := by
  classical
  rw [marks_as_sigma, marks_as_sigma]
  apply Nat.cast_le.mpr
  let destination (marked : Σ _ : Shape37, Cell37) : Σ _ : Shape37, Cell37 :=
    let t := marked.1 \ translate37 marked.2 offsets
    ⟨norm37 t, move37 (offset37 t) (move37 marked.2 v)⟩
  have properties (a : Σ _ : Shape37, Cell37)
      (ha : a ∈ (fixed37 (k + offsets.card)).sigma (markedCells source)) :=
    deletion a.1 (Finset.mem_sigma.mp ha).1 a.2
      (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).1
      (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
  apply Finset.card_le_card_of_injOn destination
  · intro a ha
    obtain ⟨removed, hm, hd, grows⟩ := properties a ha
    have card := fixed37_card (k + offsets.card) (Finset.mem_sigma.mp ha).1
    have index : (a.1 \ translate37 a.2 offsets).card - 1 = k := by
      rw [Finset.card_sdiff_of_subset removed, card]
      unfold translate37
      rw [Finset.card_image_of_injective _ (move37_injective _)]
      omega
    have hfixed := grows.mem_fixed37
    change norm37 (a.1 \ translate37 a.2 offsets) ∈
      fixed37 ((a.1 \ translate37 a.2 offsets).card - 1) at hfixed
    rw [index] at hfixed
    exact Finset.mem_sigma.mpr ⟨hfixed, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hm, invariant _ _ _ hd⟩⟩
  · intro a ha b hb same
    let ta := a.1 \ translate37 a.2 offsets
    let tb := b.1 \ translate37 b.2 offsets
    let d := offset37 ta
    let e := offset37 tb
    have eqShape : norm37 ta = norm37 tb := congrArg Sigma.fst same
    have eqMark : move37 d (move37 a.2 v) = move37 e (move37 b.2 v) :=
      congrArg (fun p : Σ _ : Shape37, Cell37 => p.2) same
    rw [move37_associate, move37_associate] at eqMark
    have eqOrigin : move37 d a.2 = move37 e b.2 := by
      apply Prod.ext
      · have h := congrArg Prod.fst eqMark
        simp only [move37] at h ⊢
        omega
      · have h := congrArg Prod.snd eqMark
        simp only [move37] at h ⊢
        omega
    have restoreA : translate37 d a.1 = norm37 ta ∪ translate37 (move37 d a.2) offsets := by
      rw [← offsets_translate]
      change translate37 d a.1 = translate37 d ta ∪ translate37 d (translate37 a.2 offsets)
      unfold translate37
      rw [← Finset.image_union]
      exact (congrArg (fun shape : Shape37 => shape.image (move37 d))
        (Finset.sdiff_union_of_subset (properties a ha).1)).symm
    have restoreB : translate37 e b.1 = norm37 tb ∪ translate37 (move37 e b.2) offsets := by
      rw [← offsets_translate]
      change translate37 e b.1 = translate37 e tb ∪ translate37 e (translate37 b.2 offsets)
      unfold translate37
      rw [← Finset.image_union]
      exact (congrArg (fun shape : Shape37 => shape.image (move37 e))
        (Finset.sdiff_union_of_subset (properties b hb).1)).symm
    have sameTranslated : translate37 d a.1 = translate37 e b.1 := by
      rw [restoreA, restoreB, eqShape, eqOrigin]
    have aFixed := (Finset.mem_sigma.mp ha).1
    have bFixed := (Finset.mem_sigma.mp hb).1
    have aNonempty := fixed37_shape_nonempty _ _ aFixed
    have bNonempty := fixed37_shape_nonempty _ _ bFixed
    have sameOriginal : a.1 = b.1 := by
      calc
        a.1 = norm37 a.1 := (fixed37_normalized _ aFixed).symm
        _ = norm37 (translate37 d a.1) := (norm37_translate d aNonempty).symm
        _ = norm37 (translate37 e b.1) := congrArg norm37 sameTranslated
        _ = norm37 b.1 := norm37_translate e bNonempty
        _ = b.1 := fixed37_normalized _ bFixed
    have sameShift : d = e := translated_shape_recovers_shift aNonempty
      (sameTranslated.trans (congrArg (translate37 e) sameOriginal.symm))
    exact Sigma.ext sameOriginal (heq_of_eq (move37_injective d (sameShift ▸ eqOrigin)))

end Klarner
