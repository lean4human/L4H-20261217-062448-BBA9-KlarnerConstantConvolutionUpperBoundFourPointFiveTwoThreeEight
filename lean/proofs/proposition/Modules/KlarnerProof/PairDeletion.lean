import KlarnerProof.CellPaths

namespace Klarner

/-- Removing two cells preserves growth when each remaining neighbor is its
designated attachment and the two attachments share an edge. -/
theorem Grows.erase_pair {s : Shape37} {r p q a b : Cell37} (grow : Grows {r} s)
    (hr : r ∈ (s.erase p).erase q)
    (ha : a ∈ (s.erase p).erase q) (hb : b ∈ (s.erase p).erase q)
    (distinct : q ≠ p) (adjacent : b ∈ near37 a)
    (fromP : ∀ x ∈ (s.erase p).erase q, x ∈ near37 p → x = a)
    (fromQ : ∀ x ∈ (s.erase p).erase q, x ∈ near37 q → x = b) :
    Grows {r} ((s.erase p).erase q) := by
  let t := (s.erase p).erase q
  let f (x : Cell37) := if x = p then a else if x = q then b else x
  have inT (x : Cell37) (hx : x ∈ s) (hp : x ≠ p) (hq : x ≠ q) : x ∈ t :=
    Finset.mem_erase.mpr ⟨hq, Finset.mem_erase.mpr ⟨hp, hx⟩⟩
  have fixed (x : Cell37) (hx : x ∈ t) : f x = x := by
    have h := Finset.mem_erase.mp hx
    simp [f, h.1, (Finset.mem_erase.mp h.2).1]
  have maps (x : Cell37) (hx : x ∈ s) : f x ∈ t := by
    by_cases hp : x = p
    · simpa only [f, hp, ite_true] using ha
    · by_cases hq : x = q
      · simpa only [f, hp, hq, distinct, ite_true, ite_false] using hb
      · simpa only [f, hp, hq, ite_false] using inT x hx hp hq
  have ab : CellPath t a b := (CellPath.refl ha).step hb adjacent
  have aa : CellPath t a a := .refl ha
  have bb : CellPath t b b := .refl hb
  apply grows_retract grow (fun _ hx => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2)
    hr f maps fixed
  intro x hx y hy near
  by_cases hp : x = p
  · by_cases hyp : y = p
    · simpa only [f, hp, hyp, ite_true] using aa
    · by_cases hyq : y = q
      · simpa only [f, hp, hyp, hyq, distinct, ite_true, ite_false] using ab
      · have yeq : y = a := fromP y (inT y hy hyp hyq) (hp ▸ near)
        rw [fixed y (inT y hy hyp hyq), yeq]
        simpa only [f, hp, ite_true] using aa
  · by_cases hq : x = q
    · by_cases hyp : y = p
      · simpa only [f, hp, hq, hyp, distinct, ite_true, ite_false] using ab.symm
      · by_cases hyq : y = q
        · simpa only [f, hp, hq, hyp, hyq, distinct, ite_true, ite_false] using bb
        · have yeq : y = b := fromQ y (inT y hy hyp hyq) (hq ▸ near)
          rw [fixed y (inT y hy hyp hyq), yeq]
          simpa only [f, hp, hq, distinct, ite_true, ite_false] using bb
    · have hxt := inT x hx hp hq
      by_cases hyp : y = p
      · have xeq : x = a := fromP x hxt (hyp ▸ near37_symm near)
        rw [fixed x hxt, xeq]
        simpa only [f, hyp, ite_true] using aa
      · by_cases hyq : y = q
        · have xeq : x = b := fromQ x hxt (hyq ▸ near37_symm near)
          rw [fixed x hxt, xeq]
          simpa only [f, hyp, hyq, distinct, ite_true, ite_false] using bb
        · have hyt := inT y hy hyp hyq
          rw [fixed x hxt, fixed y hyt]
          exact (CellPath.refl hxt).step hyt near

end Klarner
