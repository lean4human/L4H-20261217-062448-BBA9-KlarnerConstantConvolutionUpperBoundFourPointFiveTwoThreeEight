import KlarnerProof.HorizontalCut

namespace Klarner

theorem near37_symm {p q : Cell37} (h : q ∈ near37 p) : p ∈ near37 q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [near37, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  omega

theorem near37_translate (d : Cell37) {p q : Cell37} (h : q ∈ near37 p) :
    move37 d q ∈ near37 (move37 d p) := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [near37, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, move37] at h ⊢
  omega

/-- Edge-neighbor insertions before canonical translation. Repeated cells can be ignored. -/
inductive Grows (start : Shape37) : Shape37 → Prop
  | refl : Grows start start
  | insert {s : Shape37} {p q : Cell37} :
      Grows start s → p ∈ s → q ∈ near37 p → Grows start (Insert.insert q s)

theorem Grows.trans {s t u : Shape37} (first : Grows s t) (second : Grows t u) : Grows s u := by
  induction second with
  | refl => exact first
  | insert _ hp hq ih => exact ih.insert hp hq

theorem Grows.union_left {start final : Shape37} (grow : Grows start final) (rest : Shape37) :
    Grows (rest ∪ start) (rest ∪ final) := by
  induction grow with
  | refl => exact .refl
  | insert _ hp hq ih =>
    rw [Finset.union_insert]
    exact ih.insert (Finset.mem_union_right _ hp) hq

theorem Grows.translate {start final : Shape37} (grow : Grows start final) (d : Cell37) :
    Grows (translate37 d start) (translate37 d final) := by
  induction grow with
  | refl => exact .refl
  | insert _ hp hq ih =>
    unfold translate37
    rw [Finset.image_insert]
    exact ih.insert (Finset.mem_image_of_mem _ hp) (near37_translate d hq)

theorem Grows.reroot {root : Cell37} {s : Shape37} (grow : Grows {root} s) :
    ∀ p ∈ s, Grows {p} s := by
  induction grow with
  | refl =>
    intro p hp
    have h := Finset.mem_singleton.mp hp
    subst p
    exact .refl
  | @insert t r q _ hr hq ih =>
    intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · subst p
      have start : Grows ({q} : Shape37) ({q} ∪ {r}) := by
        rw [Finset.union_comm, ← Finset.insert_eq]
        exact Grows.refl.insert (Finset.mem_singleton_self q) (near37_symm hq)
      have rest := (ih r hr).union_left {q}
      rw [← Finset.insert_eq] at rest
      exact start.trans rest
    · exact (ih p h).insert hr hq

theorem Grows.attach {left right : Shape37} {p q : Cell37}
    (grow : Grows {q} right) (hp : p ∈ left) (near : q ∈ near37 p) :
    Grows left (left ∪ right) := by
  have ins : Grows left (left ∪ {q}) := by
    rw [Finset.union_comm, ← Finset.insert_eq]
    exact Grows.refl.insert hp near
  exact ins.trans (grow.union_left left)

theorem norm37_card (s : Shape37) : (norm37 s).card = s.card :=
  Finset.card_image_of_injective _ (move37_injective _)

theorem norm37_singleton (p : Cell37) : norm37 {p} = {(0, 0)} := by
  unfold norm37 translate37 offset37 low37
  simp [move37]

theorem Grows.nonempty {start final : Shape37} (grow : Grows start final)
    (hs : start.Nonempty) : final.Nonempty := by
  induction grow with
  | refl => exact hs
  | insert => exact Finset.insert_nonempty _ _

theorem Grows.mem_fixed37 {root : Cell37} {s : Shape37} (grows : Grows {root} s) :
    norm37 s ∈ fixed37 (s.card - 1) := by
  induction grows with
  | refl =>
    simp [norm37_singleton, fixed37]
  | @insert t p q g hp hq ih =>
    by_cases hmem : q ∈ t
    · simpa [Finset.insert_eq_of_mem hmem] using ih
    · let d := offset37 t
      have hcard : (Insert.insert q t).card - 1 = (t.card - 1) + 1 := by
        rw [Finset.card_insert_of_notMem hmem]
        have ht := Finset.card_pos.mpr (g.nonempty (Finset.singleton_nonempty root))
        omega
      rw [hcard, fixed37]
      refine Finset.mem_biUnion.mpr ⟨norm37 t, ih, ?_⟩
      have qstep : Insert.insert (move37 d q) (norm37 t) ∈ step37 (norm37 t) :=
        Finset.mem_image.mpr ⟨move37 d q, Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨move37 d p, (move37_mem_translate d p t).mpr hp,
            near37_translate d hq⟩, fun h => hmem ((move37_mem_translate d q t).mp h)⟩, rfl⟩
      refine Finset.mem_image.mpr ⟨_, qstep, ?_⟩
      have heq : Insert.insert (move37 d q) (norm37 t) = translate37 d (Insert.insert q t) := by
        unfold norm37 translate37
        rw [Finset.image_insert]
      rw [heq, norm37_translate _ (Finset.insert_nonempty _ _)]

theorem fixed37_grows (k : ℕ) {s : Shape37} (hs : s ∈ fixed37 k) :
    ∃ root, Grows {root} s := by
  induction k generalizing s with
  | zero =>
    have h : s = {(0, 0)} := Finset.mem_singleton.mp hs
    exact ⟨(0, 0), h.symm ▸ Grows.refl⟩
  | succ k ih =>
    rw [fixed37] at hs
    obtain ⟨t, ht, hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨p, hp, near⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hq).1
    obtain ⟨root, grows⟩ := ih ht
    refine ⟨move37 (offset37 (insert q t)) root, ?_⟩
    simpa only [norm37, translate37, Finset.image_singleton] using
      (grows.insert hp near).translate (offset37 (insert q t))

theorem fixed37_card (k : ℕ) {s : Shape37} (hs : s ∈ fixed37 k) :
    s.card = k + 1 := by
  induction k generalizing s with
  | zero =>
    have h : s = {(0, 0)} := Finset.mem_singleton.mp hs
    simp [h]
  | succ k ih =>
    rw [fixed37] at hs
    obtain ⟨t, ht, hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    rw [norm37_card, Finset.card_insert_of_notMem (Finset.mem_filter.mp hq).2, ih ht]

theorem fixed37_normalized (k : ℕ) {s : Shape37} (hs : s ∈ fixed37 k) :
    norm37 s = s := by
  cases k with
  | zero =>
    have h : s = {(0, 0)} := Finset.mem_singleton.mp hs
    simp [h, norm37_singleton]
  | succ k =>
    rw [fixed37] at hs
    obtain ⟨t, _, hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    exact norm37_translate _ (Finset.insert_nonempty _ _)

end Klarner
