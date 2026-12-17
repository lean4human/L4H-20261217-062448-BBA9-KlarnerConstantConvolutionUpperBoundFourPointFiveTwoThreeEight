import KlarnerProof.LeafDeletion

namespace Klarner

theorem translated_shape_recovers_shift {d e : Cell37} {s : Shape37}
    (nonempty : s.Nonempty) (same : translate37 d s = translate37 e s) : d = e := by
  have first (z : Cell37) := low37_translate_add Prod.fst z z.1
    (fun _ => by simp only [move37, add_comm]) nonempty
  have second (z : Cell37) := low37_translate_add Prod.snd z z.2
    (fun _ => by simp only [move37, add_comm]) nonempty
  apply Prod.ext
  · have hd := first d
    rw [same, first e] at hd
    omega
  · have hd := second d
    rw [same, second e] at hd
    omega

private theorem north_eq_of_neighbors {p q : Cell37} (h : q ∈ near37 p)
    (noWest : q ≠ west p) (noEast : q ≠ east p) (noSouth : q ≠ (p.1, p.2 - 1)) :
    q = north p := by
  simp only [near37, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h
  · exact (noEast h).elim
  · exact (noWest h).elim
  · exact h
  · exact (noSouth h).elim

private theorem north_mem_of_EMark {k : ℕ} {s : Shape37} {p : Cell37}
    (hs : s ∈ fixed37 (k+1)) (hp : p ∈ s) (mark : isEMark s p) : north p ∈ s := by
  have hcard := fixed37_card (k+1) hs
  obtain ⟨x, hx, y, hy, diff⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  obtain ⟨r, hr, notRoot⟩ : ∃ r ∈ s, p ≠ r := by
    by_cases eq : p = x
    · exact ⟨y, hy, eq.trans_ne diff⟩
    · exact ⟨x, hx, eq⟩
  obtain ⟨_, grow⟩ := fixed37_grows (k+1) hs
  obtain ⟨q, hq, near⟩ := (grow.reroot r hr).has_neighbor hp notRoot
  have h := north_eq_of_neighbors near (fun e => mark.1.1 (by simpa only [e, west] using hq))
    (fun e => mark.2 (e ▸ hq)) (fun e => mark.1.2.2.1 (e ▸ hq))
  exact h ▸ hq

private theorem erased_emark_grows {s : Shape37} {p : Cell37} {k : ℕ}
    (hs : s ∈ fixed37 (k+1)) (hp : p ∈ s) (mark : isEMark s p) :
    Grows {north p} (s.erase p) := by
  obtain ⟨_, grow⟩ := fixed37_grows (k+1) hs
  apply (grow.reroot _ (north_mem_of_EMark hs hp mark)).erase_leaf
    (anchor := north p)
  · intro he
    have h := congrArg Prod.snd he
    simp only [north] at h
    omega
  · intro q hq hnear
    exact north_eq_of_neighbors hnear (fun h => mark.1.1 (by simpa only [h, west] using hq))
      (fun h => mark.2 (h ▸ hq)) (fun h => mark.1.2.2.1 (h ▸ hq))

private theorem north_move (d p : Cell37) :
    move37 d (north p) = north (move37 d p) := by
  simpa [north] using (relative_cell_move37 d p 0 1).symm

theorem marks_as_sigma (k : ℕ) (criterion : Shape37 → Cell37 → Prop) :
    markedCount criterion (k + 1) =
      (((fixed37 k).sigma (markedCells criterion)).card : ℝ) := by
  rw [Finset.card_sigma, Nat.cast_sum]
  simp [markedCount]

theorem markedCount_delete_leaf_le (source dest : Shape37 → Cell37 → Prop)
    (isLeaf : ∀ s p, source s p → isEMark s p)
    (afterDelete : ∀ s p, source s p → dest (s.erase p) (north p))
    (invariant : ∀ d s p, dest s p → dest (translate37 d s) (move37 d p))
    (k : ℕ) :
    markedCount source (k + 2) ≤ markedCount dest (k + 1) := by
  classical
  rw [show k + 2 = k + 1 + 1 by omega, marks_as_sigma, marks_as_sigma]
  apply Nat.cast_le.mpr
  let deletion (marked : Σ _ : Shape37, Cell37) : Σ _ : Shape37, Cell37 :=
    let remainder := marked.1.erase marked.2
    ⟨norm37 remainder, move37 (offset37 remainder) (north marked.2)⟩
  apply Finset.card_le_card_of_injOn deletion
  · intro marked hmarked
    obtain ⟨hs, hp⟩ := Finset.mem_sigma.mp hmarked
    obtain ⟨hpCell, mark⟩ := Finset.mem_filter.mp hp
    have emark := isLeaf _ _ mark
    have hrest := (erased_emark_grows hs hpCell emark).mem_fixed37
    have hcard := fixed37_card (k+1) hs
    have hindex : (marked.1.erase marked.2).card - 1 = k := by
      rw [Finset.card_erase_of_mem hpCell]
      omega
    change norm37 (marked.1.erase marked.2) ∈ fixed37
      ((marked.1.erase marked.2).card - 1) at hrest
    rw [hindex] at hrest
    refine Finset.mem_sigma.mpr ⟨hrest, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · apply Finset.mem_image_of_mem
      refine Finset.mem_erase.mpr ⟨?_, north_mem_of_EMark hs hpCell emark⟩
      intro h
      have bad := congrArg Prod.snd h
      simp only [north] at bad
      omega
    · exact invariant _ _ _ (afterDelete _ _ mark)
  · intro a ha b hb h
    have hsa := (Finset.mem_sigma.mp ha).1
    have hsb := (Finset.mem_sigma.mp hb).1
    have hpa := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).1
    have hpb := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).1
    let d := offset37 (a.1.erase a.2)
    let e := offset37 (b.1.erase b.2)
    have hShape : norm37 (a.1.erase a.2) = norm37 (b.1.erase b.2) := congrArg Sigma.fst h
    have hmark : move37 d (north a.2) = move37 e (north b.2) :=
      congrArg (fun p : Σ _ : Shape37, Cell37 => p.2) h
    rw [north_move, north_move] at hmark
    have cell : move37 d a.2 = move37 e b.2 := by
      apply Prod.ext
      · simpa only [north] using congrArg Prod.fst hmark
      · have hy := congrArg Prod.snd hmark
        simp only [north] at hy
        omega
    have recoverA : translate37 d a.1 =
        insert (move37 d a.2) (norm37 (a.1.erase a.2)) := by
      conv_lhs => rw [← Finset.insert_erase hpa]
      exact Finset.image_insert _ _ _
    have recoverB : translate37 e b.1 =
        insert (move37 e b.2) (norm37 (b.1.erase b.2)) := by
      conv_lhs => rw [← Finset.insert_erase hpb]
      exact Finset.image_insert _ _ _
    have same : translate37 d a.1 = translate37 e b.1 := by
      rw [recoverA, recoverB, cell, hShape]
    have leftNonempty := fixed37_shape_nonempty (k+1) _ hsa
    have rightNonempty := fixed37_shape_nonempty (k+1) _ hsb
    have sameOriginal : a.1 = b.1 := by
      calc
        a.1 = norm37 a.1 := (fixed37_normalized (k+1) hsa).symm
        _ = norm37 (translate37 d a.1) := (norm37_translate d leftNonempty).symm
        _ = norm37 (translate37 e b.1) := congrArg norm37 same
        _ = norm37 b.1 := norm37_translate e rightNonempty
        _ = b.1 := fixed37_normalized (k+1) hsb
    have sameShift := translated_shape_recovers_shift leftNonempty (by
      calc
        translate37 d a.1 = translate37 e b.1 := same
        _ = translate37 e a.1 := congrArg (translate37 e) sameOriginal.symm)
    have sameCell : a.2 = b.2 := move37_injective d (sameShift ▸ cell)
    exact Sigma.ext sameOriginal (heq_of_eq sameCell)

private theorem erase_emark_isF {s : Shape37} {p : Cell37} (h : isEMark s p) :
    isFMark (s.erase p) (north p) := by
  have belowLeft : ((north p).1 - 1, (north p).2 - 1) = west p := by
    apply Prod.ext <;> simp only [north, west, add_sub_cancel_right]
  have below : ((north p).1, (north p).2 - 1) = p := by
    apply Prod.ext <;> simp only [north, add_sub_cancel_right]
  have belowRight : ((north p).1 + 1, (north p).2 - 1) = east p := by
    apply Prod.ext <;> simp only [north, east, add_sub_cancel_right]
  unfold isFMark
  rw [belowLeft, below, belowRight]
  exact ⟨fun e => h.1.1 (Finset.mem_erase.mp e).2, Finset.notMem_erase p s,
    fun e => h.2 (Finset.mem_erase.mp e).2⟩

private theorem erase_dmark_isG {s : Shape37} {p : Cell37}
    (h : neighborhoodMark .D s p) : isGMark (s.erase p) (north p) := by
  exact ⟨fun e => h.1.2 (Finset.mem_erase.mp e).2, erase_emark_isF ⟨h.1.1, h.2⟩⟩

private theorem erase_cmark_isE {s : Shape37} {p : Cell37}
    (h : neighborhoodMark .C s p) : isEMark (s.erase p) (north p) := by
  exact ⟨⟨fun e => h.2.1 (Finset.mem_erase.mp e).2, erase_emark_isF h.1⟩,
    fun e => h.2.2 (Finset.mem_erase.mp e).2⟩

private theorem isFMark_translate (d : Cell37) (s : Shape37) (p : Cell37)
    (h : isFMark s p) : isFMark (translate37 d s) (move37 d p) := by
  have belowLeft : ((move37 d p).1 - 1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1 - 1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p (-1) (-1) s
  have below : ((move37 d p).1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p 0 (-1) s
  have belowRight : ((move37 d p).1 + 1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1 + 1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p 1 (-1) s
  simpa only [isFMark, belowLeft, below, belowRight] using h

private theorem isEMark_translate (d : Cell37) (s : Shape37) (p : Cell37)
    (h : isEMark s p) : isEMark (translate37 d s) (move37 d p) := by
  refine ⟨(isGMark_translate d p s).mpr h.1, ?_⟩
  intro hp
  exact h.2 (by simpa [east] using
    (relative_cell_mem_translate d p 1 0 s).mp (by simpa [east] using hp))

theorem count_E_le (k : ℕ) : count .E (k + 2) ≤ count .F (k + 1) :=
  markedCount_delete_leaf_le isEMark isFMark (fun _ _ h => h)
    (fun _ _ h => erase_emark_isF h) isFMark_translate k

theorem count_D_le (k : ℕ) : count .D (k + 2) ≤ count .G (k + 1) :=
  markedCount_delete_leaf_le (neighborhoodMark .D) isGMark
    (fun _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ h => erase_dmark_isG h)
    (fun d s p h => (isGMark_translate d p s).mpr h) k

theorem count_C_le (k : ℕ) : count .C (k + 2) ≤ count .E (k + 1) :=
  markedCount_delete_leaf_le (neighborhoodMark .C) isEMark (fun _ _ h => h.1)
    (fun _ _ h => erase_cmark_isE h) isEMark_translate k

end Klarner
