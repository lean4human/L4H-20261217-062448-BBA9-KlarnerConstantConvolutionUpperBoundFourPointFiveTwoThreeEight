import KlarnerProof.MarkedPatchCounts
import KlarnerProof.ShapePartitions

namespace Klarner

abbrev MarkedShape := Σ _ : Shape37, Cell37
abbrev MarkCriterion := Shape37 → Cell37 → Prop

noncomputable def shapesWithMark (criterion : MarkCriterion) : ℕ → Finset MarkedShape
  | 0 => ∅
  | k + 1 => (fixed37 k).sigma (markedCells criterion)

theorem markedCount_card (criterion : MarkCriterion) (n : ℕ) :
    markedCount criterion n = ((shapesWithMark criterion n).card : ℝ) := by
  cases n with
  | zero => simp [markedCount, shapesWithMark]
  | succ k => exact marks_as_sigma k criterion

def relativeShape (s : Shape37) (p : Cell37) : Shape37 :=
  translate37 (-p.1, -p.2) s

theorem relativeShape_translate (d : Cell37) (s : Shape37) (p : Cell37) :
    relativeShape (translate37 d s) (move37 d p) = relativeShape s p := by
  unfold relativeShape
  rw [offsets_translate]
  congr 1
  apply Prod.ext <;> simp only [move37] <;> omega

theorem relativeShape_normalize (s : Shape37) (p : Cell37) :
    relativeShape (norm37 s) (move37 (offset37 s) p) = relativeShape s p :=
  relativeShape_translate (offset37 s) s p

theorem relativeShape_injective {k : ℕ} {s t : Shape37} {p q : Cell37}
    (hs : s ∈ fixed37 k) (ht : t ∈ fixed37 k)
    (same : relativeShape s p = relativeShape t q) : s = t ∧ p = q := by
  have hsNonempty := fixed37_shape_nonempty _ _ hs
  have htNonempty := fixed37_shape_nonempty _ _ ht
  have shape : s = t := by
    have h := congrArg norm37 same
    unfold relativeShape at h
    rw [norm37_translate _ hsNonempty, norm37_translate _ htNonempty,
      fixed37_normalized _ hs, fixed37_normalized _ ht] at h
    exact h
  subst t
  have shifts := translated_shape_recovers_shift hsNonempty same
  refine ⟨rfl, ?_⟩
  apply Prod.ext
  · have h := congrArg Prod.fst shifts
    simp only at h
    omega
  · have h := congrArg Prod.snd shifts
    simp only at h
    omega

theorem normalized_mark_mem (criterion : MarkCriterion)
    (invariant : ∀ d s p, criterion s p → criterion (translate37 d s) (move37 d p))
    {s : Shape37} {p : Cell37} (hp : p ∈ s) (grow : Grows {p} s)
    (mark : criterion s p) :
    (⟨norm37 s, move37 (offset37 s) p⟩ : MarkedShape) ∈ shapesWithMark criterion s.card := by
  classical
  have pos := Finset.card_pos.mpr (show s.Nonempty from ⟨p, hp⟩)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hk, shapesWithMark]
  have hfixed := grow.mem_fixed37
  rw [hk, Nat.succ_sub_one] at hfixed
  exact Finset.mem_sigma.mpr ⟨hfixed, Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ hp, invariant _ _ _ mark⟩⟩

theorem markedCount_le_reconstruction (source dest : MarkCriterion) (n k : ℕ)
    (rebuild : MarkedShape → Shape37)
    (pieces : ∀ s ∈ fixed37 k, ∀ p ∈ s, source s p →
      ∃ a ∈ shapesWithMark dest n, relativeShape s p = rebuild a) :
    markedCount source (k+1) ≤ markedCount dest n := by
  classical
  rw [marks_as_sigma, markedCount_card]
  apply Nat.cast_le.mpr
  have existsCode (a : MarkedShape) (ha : a ∈ (fixed37 k).sigma (markedCells source)) :
      ∃ c ∈ shapesWithMark dest n, relativeShape a.1 a.2 = rebuild c := by
    obtain ⟨hs, hm⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hp, hmark⟩ := Finset.mem_filter.mp hm
    exact pieces _ hs _ hp hmark
  let encode (a : ↥((fixed37 k).sigma (markedCells source))) :
      ↥(shapesWithMark dest n) :=
    ⟨Classical.choose (existsCode a.1 a.2), (Classical.choose_spec (existsCode a.1 a.2)).1⟩
  have injective : Function.Injective encode := by
    intro a b eq
    have ha := (Classical.choose_spec (existsCode a.1 a.2)).2
    have hb := (Classical.choose_spec (existsCode b.1 b.2)).2
    have hcode := congrArg Subtype.val eq
    change Classical.choose (existsCode a.1 a.2) = Classical.choose (existsCode b.1 b.2) at hcode
    rw [hcode] at ha
    obtain ⟨shape, mark⟩ := relativeShape_injective (Finset.mem_sigma.mp a.2).1
      (Finset.mem_sigma.mp b.2).1 (ha.trans hb.symm)
    exact Subtype.ext (Sigma.ext shape (heq_of_eq mark))
  simpa using Fintype.card_le_of_injective encode injective

noncomputable def pairChoices (left right : MarkCriterion) (n : ℕ) :
    Finset (Σ _ : ℕ × ℕ, MarkedShape × MarkedShape) :=
  (Finset.HasAntidiagonal.antidiagonal n).sigma fun ij =>
    (shapesWithMark left ij.1).product (shapesWithMark right ij.2)

theorem pairChoices_card (left right : MarkCriterion) (n : ℕ) :
    ((pairChoices left right n).card : ℝ) =
      convolution (markedCount left) (markedCount right) n := by
  simp only [pairChoices, Finset.card_sigma, Nat.cast_sum, convolution, markedCount_card]
  apply Finset.sum_congr rfl
  intro ij _
  exact_mod_cast Finset.card_product (shapesWithMark left ij.1) (shapesWithMark right ij.2)

/-- A fixed reconstruction from the two pieces gives an upper bound by the
coefficient of the product of their counting series. -/
theorem markedCount_le_convolution (source left right : MarkCriterion) (n k : ℕ)
    (rebuild : MarkedShape → MarkedShape → Shape37)
    (pieces : ∀ s ∈ fixed37 k, ∀ p ∈ s, source s p →
      ∃ i j : ℕ, ∃ a ∈ shapesWithMark left i, ∃ b ∈ shapesWithMark right j,
        i + j = n ∧ relativeShape s p = rebuild a b) :
    markedCount source (k+1) ≤ convolution (markedCount left) (markedCount right) n := by
  classical
  rw [marks_as_sigma, ← pairChoices_card]
  apply Nat.cast_le.mpr
  have existsCode (a : MarkedShape)
      (ha : a ∈ (fixed37 k).sigma (markedCells source)) :
      ∃ c ∈ pairChoices left right n, relativeShape a.1 a.2 = rebuild c.2.1 c.2.2 := by
    obtain ⟨hs, hm⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hp, hmark⟩ := Finset.mem_filter.mp hm
    obtain ⟨i, j, x, hx, y, hy, hn, eq⟩ := pieces _ hs _ hp hmark
    exact ⟨⟨(i,j), (x,y)⟩, Finset.mem_sigma.mpr ⟨
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hn, Finset.mem_product.mpr ⟨hx,hy⟩⟩, eq⟩
  let encode (a : ↥((fixed37 k).sigma (markedCells source))) :
      ↥(pairChoices left right n) :=
    ⟨Classical.choose (existsCode a.1 a.2), (Classical.choose_spec (existsCode a.1 a.2)).1⟩
  have injective : Function.Injective encode := by
    intro a b eq
    have ha := (Classical.choose_spec (existsCode a.1 a.2)).2
    have hb := (Classical.choose_spec (existsCode b.1 b.2)).2
    have hcode := congrArg Subtype.val eq
    change Classical.choose (existsCode a.1 a.2) = Classical.choose (existsCode b.1 b.2) at hcode
    rw [hcode] at ha
    obtain ⟨shape, mark⟩ := relativeShape_injective (Finset.mem_sigma.mp a.2).1
      (Finset.mem_sigma.mp b.2).1 (ha.trans hb.symm)
    exact Subtype.ext (Sigma.ext shape (heq_of_eq mark))
  simpa using Fintype.card_le_of_injective encode injective

noncomputable def tripleChoices (a b c : MarkCriterion) (n : ℕ) :
    Finset (Σ _ : ℕ × ℕ, (Σ _ : ℕ × ℕ, MarkedShape × MarkedShape) × MarkedShape) :=
  (Finset.HasAntidiagonal.antidiagonal n).sigma fun ij =>
    (pairChoices a b ij.1).product (shapesWithMark c ij.2)

theorem tripleChoices_card (a b c : MarkCriterion) (n : ℕ) :
    ((tripleChoices a b c n).card : ℝ) =
      convolution (convolution (markedCount a) (markedCount b)) (markedCount c) n := by
  simp only [tripleChoices, Finset.card_sigma, Nat.cast_sum, convolution]
  apply Finset.sum_congr rfl
  intro ij _
  change _ = convolution (markedCount a) (markedCount b) ij.1 * markedCount c ij.2
  rw [← pairChoices_card, markedCount_card]
  exact_mod_cast Finset.card_product (pairChoices a b ij.1) (shapesWithMark c ij.2)

theorem markedCount_le_tripleConvolution (source first second third : MarkCriterion) (n k : ℕ)
    (rebuild : MarkedShape → MarkedShape → MarkedShape → Shape37)
    (pieces : ∀ s ∈ fixed37 k, ∀ p ∈ s, source s p →
      ∃ i j l : ℕ, ∃ a ∈ shapesWithMark first i, ∃ b ∈ shapesWithMark second j,
        ∃ c ∈ shapesWithMark third l, i + j + l = n ∧ relativeShape s p = rebuild a b c) :
    markedCount source (k+1) ≤
      convolution (convolution (markedCount first) (markedCount second)) (markedCount third) n := by
  classical
  rw [marks_as_sigma, ← tripleChoices_card]
  apply Nat.cast_le.mpr
  have existsCode (x : MarkedShape)
      (hx : x ∈ (fixed37 k).sigma (markedCells source)) :
      ∃ code ∈ tripleChoices first second third n,
        relativeShape x.1 x.2 = rebuild code.2.1.2.1 code.2.1.2.2 code.2.2 := by
    obtain ⟨hs, hm⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hp, mark⟩ := Finset.mem_filter.mp hm
    obtain ⟨i, j, l, a, ha, b, hb, c, hc, hn, eq⟩ := pieces _ hs _ hp mark
    have hpair : (⟨(i,j), (a,b)⟩ : Σ _ : ℕ × ℕ, MarkedShape × MarkedShape) ∈
        pairChoices first second (i+j) :=
      Finset.mem_sigma.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl,
        Finset.mem_product.mpr ⟨ha, hb⟩⟩
    exact ⟨⟨(i+j,l), (⟨(i,j), (a,b)⟩, c)⟩, Finset.mem_sigma.mpr ⟨
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hn, Finset.mem_product.mpr ⟨hpair, hc⟩⟩, eq⟩
  let encode (a : ↥((fixed37 k).sigma (markedCells source))) :
      ↥(tripleChoices first second third n) :=
    ⟨Classical.choose (existsCode a.1 a.2), (Classical.choose_spec (existsCode a.1 a.2)).1⟩
  have injective : Function.Injective encode := by
    intro a b eq
    have ha := (Classical.choose_spec (existsCode a.1 a.2)).2
    have hb := (Classical.choose_spec (existsCode b.1 b.2)).2
    have hcode := congrArg Subtype.val eq
    change Classical.choose (existsCode a.1 a.2) = Classical.choose (existsCode b.1 b.2) at hcode
    rw [hcode] at ha
    obtain ⟨shape, mark⟩ := relativeShape_injective (Finset.mem_sigma.mp a.2).1
      (Finset.mem_sigma.mp b.2).1 (ha.trans hb.symm)
    exact Subtype.ext (Sigma.ext shape (heq_of_eq mark))
  simpa using Fintype.card_le_of_injective encode injective

end Klarner
