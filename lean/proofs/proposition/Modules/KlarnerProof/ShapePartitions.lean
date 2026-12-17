import KlarnerProof.CellPaths

namespace Klarner

theorem Grows.subset {start final : Shape37} (grow : Grows start final) : start ⊆ final := by
  induction grow with
  | refl => exact Finset.Subset.refl _
  | insert _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

/-- A shape grown from two disjoint seeds can be partitioned into shapes
grown separately from the respective seeds. -/
theorem Grows.split_two {seedLeft seedRight s : Shape37}
    (grow : Grows (seedLeft ∪ seedRight) s) (seedsDisjoint : Disjoint seedLeft seedRight) :
    ∃ left right : Shape37, Grows seedLeft left ∧ Grows seedRight right ∧
      Disjoint left right ∧ left ∪ right = s := by
  induction grow with
  | refl => exact ⟨_, _, .refl, .refl, seedsDisjoint, rfl⟩
  | @insert t p q prev hp near ih =>
    obtain ⟨left, right, growLeft, growRight, apart, partition⟩ := ih
    by_cases old : q ∈ t
    · rw [Finset.insert_eq_of_mem old]
      exact ⟨left, right, growLeft, growRight, apart, partition⟩
    · have hpParts : p ∈ left ∪ right := partition ▸ hp
      rcases Finset.mem_union.mp hpParts with hpL | hpR
      · have notInRight : q ∉ right := fun hm => old (partition ▸ Finset.mem_union_right left hm)
        have apart' : Disjoint (Insert.insert q left) right :=
          Finset.disjoint_left.mpr fun x hx hr =>
            (Finset.mem_insert.mp hx).elim (fun h => notInRight (h ▸ hr))
              (fun hl => Finset.disjoint_left.mp apart hl hr)
        exact ⟨Insert.insert q left, right, growLeft.insert hpL near, growRight, apart',
          by rw [Finset.insert_union, partition]⟩
      · have notInLeft : q ∉ left := fun hm => old (partition ▸ Finset.mem_union_left right hm)
        have apart' : Disjoint left (Insert.insert q right) :=
          Finset.disjoint_left.mpr fun x hl hx =>
            (Finset.mem_insert.mp hx).elim (fun h => notInLeft (h ▸ hl))
              (fun hr => Finset.disjoint_left.mp apart hl hr)
        exact ⟨left, Insert.insert q right, growLeft, growRight.insert hpR near, apart',
          by rw [Finset.union_insert, partition]⟩

theorem Grows.split_three {seedA seedB seedC s : Shape37}
    (grow : Grows ((seedA ∪ seedB) ∪ seedC) s)
    (ab : Disjoint seedA seedB) (ac : Disjoint seedA seedC) (bc : Disjoint seedB seedC) :
    ∃ a b c : Shape37, Grows seedA a ∧ Grows seedB b ∧ Grows seedC c ∧
      Disjoint a b ∧ Disjoint a c ∧ Disjoint b c ∧ (a ∪ b) ∪ c = s := by
  obtain ⟨combined, c, growAB, growC, splitC, unite⟩ :=
    grow.split_two (Finset.disjoint_union_left.mpr ⟨ac, bc⟩)
  obtain ⟨a, b, growA, growB, splitAB, uniteAB⟩ := growAB.split_two ab
  rw [← uniteAB, Finset.disjoint_union_left] at splitC
  exact ⟨a, b, c, growA, growB, growC, splitAB, splitC.1, splitC.2, uniteAB ▸ unite⟩

/-- Starting with additional cells of the final shape preserves the ability to grow it. -/
theorem Grows.enlarge_seed {start middle final : Shape37}
    (grow : Grows start final) (initial : start ⊆ middle) (inside : middle ⊆ final) :
    Grows middle final := by
  have h := grow.union_left middle
  have initialUnion : middle ∪ start = middle := Finset.union_eq_left.mpr initial
  have finish : middle ∪ final = final := Finset.union_eq_right.mpr inside
  rwa [initialUnion, finish] at h

/-- Removing cells preserves growth from retained seeds when every surviving
neighbor of a removed cell already belongs to the seeds. -/
theorem Grows.remove_from_seeds {start s removed : Shape37}
    (grow : Grows start s) (seedsRetained : Disjoint start removed)
    (boundary : ∀ p ∈ removed, ∀ q ∈ s \ removed, q ∈ near37 p → q ∈ start) :
    Grows start (s \ removed) := by
  induction grow with
  | refl =>
    have h : start \ removed = start := Finset.sdiff_eq_self_iff_disjoint.mpr seedsRetained
    rw [h]
    exact .refl
  | @insert t p q prev hp near ih =>
    have cut := ih (fun x hx y hy hyNear =>
      boundary x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hy).1,
        (Finset.mem_sdiff.mp hy).2⟩) hyNear)
    by_cases qRemoved : q ∈ removed
    · have h : Insert.insert q t \ removed = t \ removed := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hz | hz, hn⟩
          · exact (hn (hz ▸ qRemoved)).elim
          · exact ⟨hz, hn⟩
        · exact fun h => ⟨Or.inr h.1, h.2⟩
      rwa [h]
    · rw [Finset.insert_sdiff_of_notMem t qRemoved]
      by_cases pRemoved : p ∈ removed
      · have qSeed := boundary p pRemoved q
          (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, qRemoved⟩) near
        rw [Finset.insert_eq_of_mem (cut.subset qSeed)]
        exact cut
      · exact cut.insert (Finset.mem_sdiff.mpr ⟨hp, pRemoved⟩) near

end Klarner
