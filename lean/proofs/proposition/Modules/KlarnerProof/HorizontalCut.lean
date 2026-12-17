import KlarnerProof.Translations

namespace Klarner

def strictlyLeft (left right : Shape37) : Prop :=
  ∀ p ∈ left, ∀ q ∈ right, p.1 < q.1

theorem strictlyLeft_disjoint {left right : Shape37} (separate : strictlyLeft left right) :
    Disjoint left right :=
  Finset.disjoint_left.mpr fun p hp hq => (lt_irrefl p.1) (separate p hp p hq)

/-- The number of cells on the left determines a strict vertical cut of a fixed union. -/
theorem uniquely_cut_horizontally {left right otherLeft otherRight : Shape37}
    (separate : strictlyLeft left right)
    (otherSeparate : strictlyLeft otherLeft otherRight)
    (sameUnion : left ∪ right = otherLeft ∪ otherRight)
    (sameCard : left.card = otherLeft.card) :
    left = otherLeft ∧ right = otherRight := by
  classical
  have comparable : left ⊆ otherLeft ∨ otherLeft ⊆ left := by
    by_cases subset : left ⊆ otherLeft
    · exact Or.inl subset
    · right
      have witness : ∃ p ∈ left, p ∉ otherLeft := by
        by_contra h
        apply subset
        intro p hp
        by_contra hpNot
        exact h ⟨p, hp, hpNot⟩
      obtain ⟨p, hp, hpNot⟩ := witness
      have hpOtherRight : p ∈ otherRight := by
        have h := Finset.mem_union_left right hp
        rw [sameUnion] at h
        exact (Finset.mem_union.mp h).resolve_left hpNot
      intro q hq
      by_contra hqNot
      have hqRight : q ∈ right := by
        have h := Finset.mem_union_left otherRight hq
        rw [← sameUnion] at h
        exact (Finset.mem_union.mp h).resolve_left hqNot
      exact (not_lt_of_ge (otherSeparate q hq p hpOtherRight).le) (separate p hp q hqRight)
  have leftEq : left = otherLeft := by
    rcases comparable with h | h
    · exact Finset.eq_of_subset_of_card_le h (le_of_eq sameCard.symm)
    · exact (Finset.eq_of_subset_of_card_le h (le_of_eq sameCard)).symm
  subst otherLeft
  refine ⟨rfl, ?_⟩
  ext p
  constructor
  · intro hp
    have notLeft := fun hl => (lt_irrefl p.1) (separate p hl p hp)
    have both := Finset.mem_union_right left hp
    rw [sameUnion] at both
    exact (Finset.mem_union.mp both).resolve_left notLeft
  · intro hp
    have notLeft := fun hl => (lt_irrefl p.1) (otherSeparate p hl p hp)
    have both := Finset.mem_union_right left hp
    rw [← sameUnion] at both
    exact (Finset.mem_union.mp both).resolve_left notLeft

theorem strictlyLeft_translate (d : Cell37) {left right : Shape37}
    (separate : strictlyLeft left right) :
    strictlyLeft (translate37 d left) (translate37 d right) := by
  intro p hp q hq
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
  have h := separate p' hp' q' hq'
  simp only [move37]
  omega

theorem low37_translate_add (f : Cell37 → ℤ) (d : Cell37) (c : ℤ)
    (shift : ∀ p, f (move37 d p) = c + f p) {s : Shape37} (hs : s.Nonempty) :
    low37 f (translate37 d s) = c + low37 f s := by
  have ht : (translate37 d s).Nonempty := hs.image _
  simp only [low37, dite_eq_left hs, dite_eq_left ht]
  let m := (s.image f).min' (hs.image f)
  change ((translate37 d s).image f).min' (ht.image f) = c + m
  refine (Finset.min'_eq_iff _ _ _).mpr ⟨?_, ?_⟩
  · have hm : m ∈ s.image f := Finset.min'_mem _ _
    obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨move37 d p, (move37_mem_translate d p s).mpr hp,
      (shift p).trans (congrArg (c + ·) hpm)⟩
  · intro z hz
    obtain ⟨q, hq, hqz⟩ := Finset.mem_image.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hmin : m ≤ f p := Finset.min'_le _ _ (Finset.mem_image_of_mem f hp)
    rw [← hqz, shift]
    omega

theorem norm37_translate (d : Cell37) {s : Shape37} (hs : s.Nonempty) :
    norm37 (translate37 d s) = norm37 s := by
  have hx := low37_translate_add Prod.fst d d.1 (fun _ => by simp only [move37, add_comm]) hs
  have hy := low37_translate_add Prod.snd d d.2 (fun _ => by simp only [move37, add_comm]) hs
  unfold norm37 translate37
  rw [Finset.image_image]
  apply congrArg (fun f : Cell37 → Cell37 => s.image f)
  funext p
  change move37 (offset37 (translate37 d s)) (move37 d p) = move37 (offset37 s) p
  apply Prod.ext
  · simp only [move37, offset37]
    rw [hx]
    omega
  · simp only [move37, offset37]
    rw [hy]
    omega

/-- After a strict horizontal gluing, normalization preserves the two translation classes. -/
theorem recover_normalized_parts {left right otherLeft otherRight : Shape37}
    (hl : left.Nonempty) (hr : right.Nonempty)
    (hol : otherLeft.Nonempty) (hor : otherRight.Nonempty)
    (separate : strictlyLeft left right) (otherSeparate : strictlyLeft otherLeft otherRight)
    (sameNorm : norm37 (left ∪ right) = norm37 (otherLeft ∪ otherRight))
    (sameCard : left.card = otherLeft.card) :
    norm37 left = norm37 otherLeft ∧ norm37 right = norm37 otherRight := by
  let d := offset37 (left ∪ right)
  let e := offset37 (otherLeft ∪ otherRight)
  have hUnion : translate37 d left ∪ translate37 d right =
      translate37 e otherLeft ∪ translate37 e otherRight := by
    unfold norm37 at sameNorm
    change translate37 d (left ∪ right) = translate37 e (otherLeft ∪ otherRight) at sameNorm
    simpa only [translate37, Finset.image_union] using sameNorm
  have hCard : (translate37 d left).card = (translate37 e otherLeft).card := by
    unfold translate37
    rw [Finset.card_image_of_injective _ (move37_injective _),
      Finset.card_image_of_injective _ (move37_injective _)]
    exact sameCard
  obtain ⟨hLeft, hRight⟩ := uniquely_cut_horizontally
    (strictlyLeft_translate d separate) (strictlyLeft_translate e otherSeparate) hUnion hCard
  constructor
  · rw [← norm37_translate d hl, ← norm37_translate e hol, hLeft]
  · rw [← norm37_translate d hr, ← norm37_translate e hor, hRight]

end Klarner
