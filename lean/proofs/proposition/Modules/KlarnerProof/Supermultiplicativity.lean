import KlarnerProof.ShapeGrowth

namespace Klarner

private theorem exists_rightmost {s : Shape37} (hs : s.Nonempty) :
    ∃ p ∈ s, ∀ r ∈ s, r.1 ≤ p.1 := by
  let x := (s.image Prod.fst).max' (hs.image Prod.fst)
  have hx : x ∈ s.image Prod.fst := Finset.max'_mem _ _
  obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
  refine ⟨p, hp, fun r hr => ?_⟩
  rw [hpx]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hr)

private theorem exists_leftmost {s : Shape37} (hs : s.Nonempty) :
    ∃ p ∈ s, ∀ r ∈ s, p.1 ≤ r.1 := by
  let x := (s.image Prod.fst).min' (hs.image Prod.fst)
  have hx : x ∈ s.image Prod.fst := Finset.min'_mem _ _
  obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
  refine ⟨p, hp, fun r hr => ?_⟩
  rw [hpx]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hr)

private theorem exists_gluing {s t : Shape37} (hs : s.Nonempty) (ht : t.Nonempty) :
    ∃ d : Cell37, strictlyLeft s (translate37 d t) ∧
      ∃ p ∈ s, ∃ q ∈ t, move37 d q ∈ near37 p := by
  obtain ⟨p, hp, rightmost⟩ := exists_rightmost hs
  obtain ⟨q, hq, leftmost⟩ := exists_leftmost ht
  let d : Cell37 := (p.1 + 1 - q.1, p.2 - q.2)
  refine ⟨d, ?_, p, hp, q, hq, ?_⟩
  · intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    have h₁ := rightmost a ha
    have h₂ := leftmost r hr
    simp only [move37, d]
    omega
  · have moved : move37 d q = (p.1 + 1, p.2) := by
      apply Prod.ext <;> simp only [move37, d] <;> omega
    simp [moved, near37]

private theorem normalized_gluing {i j : ℕ} {s t : Shape37}
    (hs : s ∈ fixed37 i) (ht : t ∈ fixed37 j) {d : Cell37}
    (separation : strictlyLeft s (translate37 d t))
    (touch : ∃ p ∈ s, ∃ q ∈ t, move37 d q ∈ near37 p) :
    norm37 (s ∪ translate37 d t) ∈ fixed37 (i + j + 1) := by
  obtain ⟨p, hp, q, hq, near⟩ := touch
  obtain ⟨rootS, growsS⟩ := fixed37_grows i hs
  obtain ⟨rootT, growsT⟩ := fixed37_grows j ht
  have growsMoved : Grows {move37 d q} (translate37 d t) := by
    simpa only [translate37, Finset.image_singleton] using (growsT.reroot q hq).translate d
  have grows := growsS.trans (growsMoved.attach hp near)
  have hcard : (s ∪ translate37 d t).card - 1 = i + j + 1 := by
    rw [Finset.card_union_of_disjoint (strictlyLeft_disjoint separation), fixed37_card i hs]
    unfold translate37
    rw [Finset.card_image_of_injective _ (move37_injective _), fixed37_card j ht]
    omega
  simpa only [hcard] using grows.mem_fixed37

theorem fixed37_card_super (i j : ℕ) :
    (fixed37 i).card * (fixed37 j).card ≤ (fixed37 (i + j + 1)).card := by
  classical
  let pairs := (fixed37 i).product (fixed37 j)
  have gluing (ab : ↥pairs) :
      ∃ d : Cell37, strictlyLeft ab.1.1 (translate37 d ab.1.2) ∧
        ∃ p ∈ ab.1.1, ∃ q ∈ ab.1.2, move37 d q ∈ near37 p := by
    have h := Finset.mem_product.mp ab.2
    exact exists_gluing (fixed37_shape_nonempty i _ h.1) (fixed37_shape_nonempty j _ h.2)
  let displacement (ab : ↥pairs) := Classical.choose (gluing ab)
  let join (ab : ↥pairs) : ↥(fixed37 (i + j + 1)) :=
    ⟨norm37 (ab.1.1 ∪ translate37 (displacement ab) ab.1.2),
      normalized_gluing (Finset.mem_product.mp ab.2).1 (Finset.mem_product.mp ab.2).2
        (Classical.choose_spec (gluing ab)).1 (Classical.choose_spec (gluing ab)).2⟩
  have injective : Function.Injective join := by
    intro ab cd same
    have hab := Finset.mem_product.mp ab.2
    have hcd := Finset.mem_product.mp cd.2
    have habLeft := fixed37_shape_nonempty i _ hab.1
    have habRight := fixed37_shape_nonempty j _ hab.2
    have hcdLeft := fixed37_shape_nonempty i _ hcd.1
    have hcdRight := fixed37_shape_nonempty j _ hcd.2
    have sameNorm := congrArg Subtype.val same
    have sameCard := (fixed37_card i hab.1).trans (fixed37_card i hcd.1).symm
    obtain ⟨left, right⟩ := recover_normalized_parts habLeft (habRight.image _) hcdLeft
      (hcdRight.image _) (Classical.choose_spec (gluing ab)).1
      (Classical.choose_spec (gluing cd)).1 sameNorm sameCard
    rw [fixed37_normalized i hab.1, fixed37_normalized i hcd.1] at left
    change norm37 (translate37 (displacement ab) ab.1.2) =
      norm37 (translate37 (displacement cd) cd.1.2) at right
    rw [norm37_translate _ habRight, norm37_translate _ hcdRight,
      fixed37_normalized j hab.2, fixed37_normalized j hcd.2] at right
    exact Subtype.ext (Prod.ext left right)
  have compare := Fintype.card_le_of_injective join injective
  simpa [pairs] using compare

theorem fixedN37_super (m n : ℕ) :
    fixedN37 m * fixedN37 n ≤ fixedN37 (m + n) := by
  have indexZero : fixedN37 0 = 1 := by norm_num [fixedN37, fixed37]
  rcases m with _ | i
  · simp [indexZero]
  rcases n with _ | j
  · simp [indexZero]
  unfold fixedN37
  have index : i.succ + j.succ - 1 = i + j + 1 := by omega
  rw [index]
  simp only [Nat.succ_sub_one]
  exact_mod_cast fixed37_card_super i j

end Klarner
