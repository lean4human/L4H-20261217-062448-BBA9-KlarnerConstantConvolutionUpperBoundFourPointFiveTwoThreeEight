import KlarnerProof.MarkedPatchCounts

namespace Klarner

def mirror (p : Cell37) : Cell37 := (-p.1, p.2)
def reflectShape (s : Shape37) : Shape37 := s.image mirror

theorem mirror_involutive (p : Cell37) : mirror (mirror p) = p := by
  apply Prod.ext <;> simp [mirror]

theorem mirror_injective : Function.Injective mirror :=
  Function.LeftInverse.injective mirror_involutive

theorem reflectShape_involutive (s : Shape37) : reflectShape (reflectShape s) = s := by
  unfold reflectShape
  rw [Finset.image_image]
  have f : mirror ∘ mirror = id := funext mirror_involutive
  rw [f, Finset.image_id]

theorem mirror_mem_reflectShape (s : Shape37) (p : Cell37) :
    mirror p ∈ reflectShape s ↔ p ∈ s := by
  simp [reflectShape, Finset.mem_image, mirror_injective.eq_iff]

theorem mirror_translate (d p : Cell37) :
    mirror (move37 d p) = move37 (mirror d) (mirror p) := by
  apply Prod.ext <;> simp [mirror, move37, add_comm]

theorem reflectShape_translate (d : Cell37) (s : Shape37) :
    reflectShape (translate37 d s) = translate37 (mirror d) (reflectShape s) := by
  simp only [reflectShape, translate37, Finset.image_image, Function.comp_def, mirror_translate]

theorem mirror_relative (p : Cell37) (i j : ℤ) :
    mirror (p.1 + i, p.2 + j) = ((mirror p).1 - i, (mirror p).2 + j) := by
  apply Prod.ext <;> simp [mirror, sub_eq_add_neg, add_comm]

theorem near37_reflect {p q : Cell37} (near : q ∈ near37 p) :
    mirror q ∈ near37 (mirror p) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [near37, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, mirror] at near ⊢
  omega

theorem Grows.reflect {s t : Shape37} (grow : Grows s t) :
    Grows (reflectShape s) (reflectShape t) := by
  induction grow with
  | refl => exact .refl
  | insert _ hp near ih =>
    unfold reflectShape
    rw [Finset.image_insert]
    exact ih.insert (Finset.mem_image_of_mem _ hp) (near37_reflect near)

theorem reflectShape_fixed (k : ℕ) {s : Shape37} (hs : s ∈ fixed37 k) :
    norm37 (reflectShape s) ∈ fixed37 k := by
  obtain ⟨r, grow⟩ := fixed37_grows k hs
  have h : Grows {mirror r} (reflectShape s) := by
    simpa only [reflectShape, Finset.image_singleton] using grow.reflect
  have card : (reflectShape s).card - 1 = k := by
    rw [reflectShape, Finset.card_image_of_injective _ mirror_injective, fixed37_card k hs]
    omega
  simpa only [card] using h.mem_fixed37

theorem normalize_reflection_twice {s : Shape37} (hs : s.Nonempty) :
    norm37 (reflectShape (norm37 (reflectShape s))) = norm37 s := by
  conv_lhs => arg 1; arg 1; unfold norm37
  rw [reflectShape_translate, reflectShape_involutive, norm37_translate _ hs]

theorem markedCount_reflect_le (source dest : Shape37 → Cell37 → Prop)
    (reflects : ∀ s p, source s p → dest (reflectShape s) (mirror p))
    (invariant : ∀ d s p, dest s p → dest (translate37 d s) (move37 d p))
    (n : ℕ) : markedCount source n ≤ markedCount dest n := by
  cases n with
  | zero => simp [markedCount]
  | succ k =>
    rw [marks_as_sigma, marks_as_sigma]
    classical
    apply Nat.cast_le.mpr
    let reflect (a : Σ _ : Shape37, Cell37) : Σ _ : Shape37, Cell37 :=
      ⟨norm37 (reflectShape a.1), move37 (offset37 (reflectShape a.1)) (mirror a.2)⟩
    apply Finset.card_le_card_of_injOn reflect
    · intro a ha
      obtain ⟨hs, hm⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hp, mark⟩ := Finset.mem_filter.mp hm
      refine Finset.mem_sigma.mpr ⟨reflectShape_fixed k hs, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image_of_mem _ ((mirror_mem_reflectShape a.1 a.2).mpr hp)
      · exact invariant _ _ _ (reflects _ _ mark)
    · intro a ha b hb h
      have ah := (Finset.mem_sigma.mp ha).1
      have bh := (Finset.mem_sigma.mp hb).1
      have normalized : norm37 (reflectShape a.1) = norm37 (reflectShape b.1) := congrArg Sigma.fst h
      have shape : a.1 = b.1 := by
        calc
          a.1 = norm37 a.1 := (fixed37_normalized _ ah).symm
          _ = norm37 (reflectShape (norm37 (reflectShape a.1))) :=
            (normalize_reflection_twice (fixed37_shape_nonempty _ _ ah)).symm
          _ = norm37 (reflectShape (norm37 (reflectShape b.1))) :=
            congrArg (norm37 ∘ reflectShape) normalized
          _ = norm37 b.1 := normalize_reflection_twice (fixed37_shape_nonempty _ _ bh)
          _ = b.1 := fixed37_normalized _ bh
      have mark := congrArg (fun a : Σ _ : Shape37, Cell37 => a.2) h
      change move37 (offset37 (reflectShape a.1)) (mirror a.2) =
        move37 (offset37 (reflectShape b.1)) (mirror b.2) at mark
      rw [← shape] at mark
      exact Sigma.ext shape (heq_of_eq (mirror_injective (move37_injective _ mark)))

end Klarner
