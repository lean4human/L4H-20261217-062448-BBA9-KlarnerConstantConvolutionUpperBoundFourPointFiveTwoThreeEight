import KlarnerProof.ShapeGrowth

namespace Klarner

inductive CellPath (s : Shape37) (root : Cell37) : Cell37 → Prop
  | refl : root ∈ s → CellPath s root root
  | step {p q : Cell37} : CellPath s root p → q ∈ s → q ∈ near37 p → CellPath s root q

theorem CellPath.endpoint {s : Shape37} {p q : Cell37} (path : CellPath s p q) : q ∈ s := by
  cases path with
  | refl h => exact h
  | step _ h _ => exact h

theorem CellPath.mono {s t : Shape37} {p q : Cell37} (path : CellPath s p q) (h : s ⊆ t) :
    CellPath t p q := by
  induction path with
  | refl hi => exact .refl (h hi)
  | step _ hq near ih => exact ih.step (h hq) near

theorem CellPath.trans {s : Shape37} {p q r : Cell37} (first : CellPath s p q)
    (second : CellPath s q r) : CellPath s p r := by
  induction second with
  | refl => exact first
  | step _ hv near ih => exact ih.step hv near

theorem CellPath.symm {s : Shape37} {p q : Cell37} (path : CellPath s p q) : CellPath s q p := by
  induction path with
  | refl h => exact .refl h
  | step prev hq near ih =>
    exact ((CellPath.refl hq).step prev.endpoint (near37_symm near)).trans ih

theorem CellPath.map {s t : Shape37} {p q : Cell37} (path : CellPath s p q)
    (f : Cell37 → Cell37) (hm : ∀ x ∈ s, f x ∈ t)
    (hedge : ∀ x ∈ s, ∀ y ∈ s, y ∈ near37 x → CellPath t (f x) (f y)) :
    CellPath t (f p) (f q) := by
  induction path with
  | refl hs => exact .refl (hm _ hs)
  | step prev hq near ih => exact ih.trans (hedge _ prev.endpoint _ hq near)

theorem Grows.path {r : Cell37} {s : Shape37} (grow : Grows {r} s)
    {p : Cell37} (hp : p ∈ s) : CellPath s r p := by
  induction grow generalizing p with
  | refl =>
    obtain rfl := Finset.mem_singleton.mp hp
    exact .refl hp
  | @insert t x y prev hx near ih =>
    rcases Finset.mem_insert.mp hp with h | h
    · subst p
      exact ((ih hx).mono (fun z hz => Finset.mem_insert_of_mem hz)).step
        (Finset.mem_insert_self y t) near
    · exact (ih h).mono (fun z hz => Finset.mem_insert_of_mem hz)

private theorem CellPath.crossing {s t : Shape37} {p q : Cell37} (path : CellPath s p q)
    (hp : p ∈ t) (hq : q ∉ t) :
    ∃ x ∈ t, ∃ y ∈ s, y ∉ t ∧ y ∈ near37 x := by
  induction path with
  | refl => exact (hq hp).elim
  | @step x y prev hy near ih =>
    by_cases hx : x ∈ t
    · exact ⟨x, hx, y, hy, hq, near⟩
    · exact ih hx

theorem grows_of_paths {s : Shape37} {r : Cell37} (hr : r ∈ s)
    (paths : ∀ p ∈ s, CellPath s r p) : Grows {r} s := by
  have extend (m : ℕ) : ∀ t : Shape37, s.card - t.card = m → t ⊆ s → r ∈ t →
      Grows {r} t → Grows {r} s := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t hsize ht hrT grow
      by_cases equal : t = s
      · exact equal ▸ grow
      · have miss : ∃ p ∈ s, p ∉ t := by
          by_contra h
          apply equal
          apply Finset.Subset.antisymm ht
          intro p hp
          by_contra notIn
          exact h ⟨p, hp, notIn⟩
        obtain ⟨p, hp, hmiss⟩ := miss
        obtain ⟨x, hx, y, hy, hyMiss, near⟩ := (paths p hp).crossing hrT hmiss
        have tSub : insert y t ⊆ s := Finset.insert_subset hy ht
        have hle := Finset.card_le_card tSub
        rw [Finset.card_insert_of_notMem hyMiss] at hle
        apply ih (s.card - (insert y t).card) _ (insert y t) rfl tSub
          (Finset.mem_insert_of_mem hrT) (grow.insert hx near)
        rw [Finset.card_insert_of_notMem hyMiss]
        omega
  apply extend (s.card - ({r} : Shape37).card) {r} rfl
  · exact Finset.singleton_subset_iff.mpr hr
  · exact Finset.mem_singleton_self r
  · exact .refl

theorem grows_retract {s t : Shape37} {r : Cell37} (grow : Grows {r} s)
    (ht : t ⊆ s) (hr : r ∈ t)
    (f : Cell37 → Cell37) (hm : ∀ x ∈ s, f x ∈ t) (fixed : ∀ x ∈ t, f x = x)
    (hedge : ∀ x ∈ s, ∀ y ∈ s, y ∈ near37 x → CellPath t (f x) (f y)) :
    Grows {r} t := by
  apply grows_of_paths hr
  intro p hp
  have h := (grow.path (ht hp)).map f hm hedge
  rwa [fixed r hr, fixed p hp] at h

end Klarner
