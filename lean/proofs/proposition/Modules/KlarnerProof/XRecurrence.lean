import KlarnerProof.MarkedPatchCounts
import KlarnerProof.PairDeletion
import KlarnerProof.Reflection

namespace Klarner

private def xLeftMissing (s : Shape37) (p : Cell37) : Prop :=
  neighborhoodMark .X s p ∧ north p ∉ s

private def xRightMissing (s : Shape37) (p : Cell37) : Prop :=
  (neighborhoodMark .X s p ∧ north p ∈ s) ∧ northEast p ∉ s

private def xBoth (s : Shape37) (p : Cell37) : Prop :=
  (neighborhoodMark .X s p ∧ north p ∈ s) ∧ northEast p ∈ s

private def pairOffsets : Shape37 := {(0, 0), (1, 0)}

private theorem patch_single (p : Cell37) :
    translate37 p ({(0, 0)} : Shape37) = {p} := by
  simp [translate37, move37]

private theorem patch_pair (p : Cell37) :
    translate37 p pairOffsets = {p, east p} := by
  simp [translate37, move37, pairOffsets, east, add_comm]

private theorem north_east (p : Cell37) : north (east p) = northEast p := rfl

private theorem east_north (p : Cell37) : east (north p) = northEast p := rfl

private theorem north_ne_self (p : Cell37) : north p ≠ p := by
  simp [north, Prod.ext_iff]

private theorem east_ne_self (p : Cell37) : east p ≠ p := by
  simp [east, Prod.ext_iff]

private theorem north_ne_east (p : Cell37) : north p ≠ east p := by
  simp [north, east, Prod.ext_iff]

private theorem northEast_ne_self (p : Cell37) : northEast p ≠ p := by
  simp [northEast, Prod.ext_iff]

private theorem northEast_ne_east (p : Cell37) : northEast p ≠ east p := by
  simp [northEast, east, Prod.ext_iff]

private theorem x_east_present {s : Shape37} {p : Cell37} (h : neighborhoodMark .X s p) :
    east p ∈ s := h.1.1.2

private theorem x_left_neighbors {s : Shape37} {p q : Cell37} (h : neighborhoodMark .X s p)
    (hq : q ∈ s) (near : q ∈ near37 p) : q = east p ∨ q = north p := by
  simp only [near37, Finset.mem_insert, Finset.mem_singleton] at near
  rcases near with eq | eq | eq | eq
  · exact Or.inl eq
  · exact (h.1.1.1.1 (eq ▸ hq)).elim
  · exact Or.inr eq
  · exact (h.1.1.1.2.2.1 (eq ▸ hq)).elim

private theorem x_right_neighbors {s : Shape37} {p q : Cell37} (h : neighborhoodMark .X s p)
    (hq : q ∈ s) (near : q ∈ near37 (east p)) : q = p ∨ q = northEast p := by
  have right : (((east p).1 + 1), (east p).2) = eastTwo p := by
    apply Prod.ext
    · simp only [east, eastTwo]
      omega
    · rfl
  have left : (((east p).1 - 1), (east p).2) = p := by
    apply Prod.ext <;> simp [east]
  simp only [near37, Finset.mem_insert, Finset.mem_singleton, left, right] at near
  rcases near with eq | eq | eq | eq
  · exact (h.2 (eq ▸ hq)).elim
  · exact Or.inl eq
  · exact Or.inr eq
  · have hsouth : ((east p).1, (east p).2 - 1) ∈ s := eq ▸ hq
    exact (h.1.1.1.2.2.2 hsouth).elim

private theorem erase_left_grows {s : Shape37} {p : Cell37} {k : ℕ}
    (hs : s ∈ fixed37 k) (mark : xLeftMissing s p) :
    Grows {east p} (s.erase p) := by
  obtain ⟨_, grow⟩ := fixed37_grows k hs
  apply (grow.reroot _ (x_east_present mark.1)).erase_leaf (east_ne_self p)
  intro q hq near
  rcases x_left_neighbors mark.1 hq near with eq | eq
  · exact eq
  · exact (mark.2 (eq ▸ hq)).elim

private theorem erase_right_then_left_grows {s : Shape37} {p : Cell37} {k : ℕ}
    (hs : s ∈ fixed37 k) (mark : xRightMissing s p) :
    Grows {north p} ((s.erase (east p)).erase p) := by
  obtain ⟨_, grow⟩ := fixed37_grows k hs
  have first : Grows {north p} (s.erase (east p)) := by
    apply (grow.reroot _ mark.1.2).erase_leaf (north_ne_east p)
    intro q hq near
    rcases x_right_neighbors mark.1.1 hq near with eq | eq
    · exact eq
    · exact (mark.2 (eq ▸ hq)).elim
  apply first.erase_leaf (north_ne_self p)
  intro q hq near
  rcases x_left_neighbors mark.1.1 (Finset.mem_erase.mp hq).2 near with eq | eq
  · exact ((Finset.mem_erase.mp hq).1 eq).elim
  · exact eq

private theorem erase_both_grows {s : Shape37} {p : Cell37} {k : ℕ}
    (hs : s ∈ fixed37 k) (mark : xBoth s p) :
    Grows {north p} ((s.erase p).erase (east p)) := by
  obtain ⟨_, grow⟩ := fixed37_grows k hs
  have ha : north p ∈ (s.erase p).erase (east p) :=
    Finset.mem_erase.mpr ⟨north_ne_east p, Finset.mem_erase.mpr ⟨north_ne_self p, mark.1.2⟩⟩
  have hb : northEast p ∈ (s.erase p).erase (east p) :=
    Finset.mem_erase.mpr ⟨northEast_ne_east p, Finset.mem_erase.mpr ⟨northEast_ne_self p, mark.2⟩⟩
  apply (grow.reroot _ mark.1.2).erase_pair ha ha hb (east_ne_self p)
  · simp [near37, north, northEast]
  · intro q hq near
    rcases x_left_neighbors mark.1.1 (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2 near with eq | eq
    · exact ((Finset.mem_erase.mp hq).1 eq).elim
    · exact eq
  · intro q hq near
    rcases x_right_neighbors mark.1.1 (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2 near with eq | eq
    · exact ((Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 eq).elim
    · exact eq

private theorem translate_D (d : Cell37) (s : Shape37) (p : Cell37)
    (h : neighborhoodMark .D s p) : neighborhoodMark .D (translate37 d s) (move37 d p) := by
  have left : northWest (move37 d p) ∈ translate37 d s ↔ northWest p ∈ s := by
    simpa [northWest, sub_eq_add_neg] using relative_cell_mem_translate d p (-1) 1 s
  have right : east (move37 d p) ∈ translate37 d s ↔ east p ∈ s := by
    simpa [east] using relative_cell_mem_translate d p 1 0 s
  exact ⟨⟨(isGMark_translate d p s).mpr h.1.1, fun hp => h.1.2 (left.mp hp)⟩,
    fun hp => h.2 (right.mp hp)⟩

private theorem translate_U (d : Cell37) (s : Shape37) (p : Cell37)
    (h : neighborhoodMark .U s p) : neighborhoodMark .U (translate37 d s) (move37 d p) := by
  have belowLeft : ((move37 d p).1 - 1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1 - 1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p (-1) (-1) s
  have below : ((move37 d p).1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p 0 (-1) s
  have belowRight : ((move37 d p).1 + 1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1 + 1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p 1 (-1) s
  have belowFarRight : southEastTwo (move37 d p) ∈ translate37 d s ↔ southEastTwo p ∈ s := by
    simpa [southEastTwo, sub_eq_add_neg] using relative_cell_mem_translate d p 2 (-1) s
  have right : east (move37 d p) ∈ translate37 d s ↔ east p ∈ s := by
    simpa [east] using relative_cell_mem_translate d p 1 0 s
  simpa only [neighborhoodMark, isFMark, belowLeft, below, belowRight, belowFarRight, right] using h

private theorem xLeftMissing_D {s : Shape37} {p : Cell37} (h : xLeftMissing s p) :
    neighborhoodMark .D (s.erase p) (east p) := by
  have hy := h.1.1.1.1.2
  have westEast : ((east p).1 - 1, (east p).2) = p := by
    apply Prod.ext <;> simp [east]
  have westBelow : ((east p).1 - 1, (east p).2 - 1) = (p.1, p.2 - 1) := by
    apply Prod.ext <;> simp [east]
  have rightBelow : ((east p).1 + 1, (east p).2 - 1) = southEastTwo p := by
    apply Prod.ext <;> simp only [east, southEastTwo, one_add_one_eq_two, add_assoc]
  have above : northWest (east p) = north p := by
    apply Prod.ext <;> simp [northWest, east, north]
  have right : east (east p) = eastTwo p := by
    apply Prod.ext <;> simp only [east, eastTwo, one_add_one_eq_two, add_assoc]
  simp only [neighborhoodMark, isHMark, isGMark, isFMark, westEast, westBelow, rightBelow, above, right]
  exact ⟨⟨⟨Finset.notMem_erase p s, fun hm => hy.2.1 (Finset.mem_erase.mp hm).2,
    fun hm => hy.2.2 (Finset.mem_erase.mp hm).2,
    fun hm => h.1.1.2 (Finset.mem_erase.mp hm).2⟩,
    fun hm => h.2 (Finset.mem_erase.mp hm).2⟩, fun hm => h.1.2 (Finset.mem_erase.mp hm).2⟩

private theorem erased_below_left (p : Cell37) :
    ((north p).1 - 1, (north p).2 - 1) = west p := by
  apply Prod.ext <;> simp [north, west]

private theorem erased_below (p : Cell37) : ((north p).1, (north p).2 - 1) = p := by
  apply Prod.ext <;> simp [north]

private theorem erased_below_right (p : Cell37) :
    ((north p).1 + 1, (north p).2 - 1) = east p := by
  apply Prod.ext <;> simp [north, east]

private theorem xPair_F {s : Shape37} {p : Cell37} (h : neighborhoodMark .X s p) :
    isFMark ((s.erase p).erase (east p)) (north p) := by
  simp only [isFMark, erased_below_left, erased_below, erased_below_right]
  exact ⟨fun hm => h.1.1.1.1 (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2,
    fun hm => Finset.notMem_erase p s (Finset.mem_erase.mp hm).2,
    Finset.notMem_erase _ _⟩

private theorem xRightMissing_east {s : Shape37} {p : Cell37} (h : xRightMissing s p) :
    isFMark ((s.erase p).erase (east p)) (north p) ∧
      east (north p) ∉ ((s.erase p).erase (east p)) := by
  exact ⟨xPair_F h.1.1, fun hm => h.2 (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2⟩

private theorem xBoth_U {s : Shape37} {p : Cell37} (h : xBoth s p) :
    neighborhoodMark .U ((s.erase p).erase (east p)) (north p) := by
  have belowFar : southEastTwo (north p) = eastTwo p := by
    apply Prod.ext <;> simp [north, southEastTwo, eastTwo]
  refine ⟨xPair_F h.1.1, ?_, ?_⟩
  · rw [belowFar]
    exact fun hm => h.1.1.2 (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
  · exact Finset.mem_erase.mpr ⟨northEast_ne_east p,
      Finset.mem_erase.mpr ⟨northEast_ne_self p, h.2⟩⟩

private def eastMissing (s : Shape37) (p : Cell37) : Prop :=
  isFMark s p ∧ east p ∉ s

private theorem translate_eastMissing (d : Cell37) (s : Shape37) (p : Cell37)
    (h : eastMissing s p) : eastMissing (translate37 d s) (move37 d p) := by
  have b₁ : ((move37 d p).1 - 1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1 - 1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p (-1) (-1) s
  have b₂ : ((move37 d p).1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p 0 (-1) s
  have b₃ : ((move37 d p).1 + 1, (move37 d p).2 - 1) ∈ translate37 d s ↔
      (p.1 + 1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg] using relative_cell_mem_translate d p 1 (-1) s
  have right : east (move37 d p) ∈ translate37 d s ↔ east p ∈ s := by
    simpa [east] using relative_cell_mem_translate d p 1 0 s
  simpa only [eastMissing, isFMark, b₁, b₂, b₃, right] using h

private theorem erase_pair_set (s : Shape37) (p : Cell37) :
    s \ translate37 p pairOffsets = (s.erase p).erase (east p) := by
  rw [patch_pair]
  ext r
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem x_left_missing_bound (k : ℕ) :
    markedCount xLeftMissing (k+2) ≤ count .D (k+1) := by
  have h := markedCount_delete_patch_le xLeftMissing (neighborhoodMark .D) {(0,0)} (1,0) k
  have bounds := h (by
    intro s hs p hp mark
    have moveE : move37 p ((1,0) : Cell37) = east p := by simp [move37, east, add_comm]
    dsimp only
    rw [patch_single, moveE, Finset.sdiff_singleton_eq_erase]
    exact ⟨Finset.singleton_subset_iff.mpr hp, Finset.mem_erase.mpr
      ⟨east_ne_self p, x_east_present mark.1⟩, xLeftMissing_D mark,
      erase_left_grows (by simpa using hs) mark⟩) translate_D
  simpa [count] using bounds

private theorem x_right_missing_bound (k : ℕ) :
    markedCount xRightMissing (k+3) ≤ markedCount eastMissing (k+1) := by
  have h := markedCount_delete_patch_le xRightMissing eastMissing pairOffsets (0,1) k
  have bounds := h (by
    intro s hs p hp mark
    have moveN : move37 p ((0,1) : Cell37) = north p := by simp [move37, north, add_comm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [patch_pair]
      simp [Finset.insert_subset, hp, x_east_present mark.1.1]
    · rw [erase_pair_set, moveN]
      exact Finset.mem_erase.mpr ⟨north_ne_east p, Finset.mem_erase.mpr ⟨north_ne_self p, mark.1.2⟩⟩
    · rw [erase_pair_set, moveN]
      exact xRightMissing_east mark
    · rw [erase_pair_set, moveN]
      have permute : (s.erase p).erase (east p) = (s.erase (east p)).erase p := by
        ext r
        simp only [Finset.mem_erase]
        tauto
      rw [permute]
      exact erase_right_then_left_grows hs mark) translate_eastMissing
  simpa [pairOffsets, Finset.card_pair (by decide : ((0, 0) : Cell37) ≠ (1, 0)), Nat.add_assoc] using bounds

private theorem x_both_bound (k : ℕ) :
    markedCount xBoth (k+3) ≤ count .U (k+1) := by
  have h := markedCount_delete_patch_le xBoth (neighborhoodMark .U) pairOffsets (0,1) k
  have bounds := h (by
    intro s hs p hp mark
    have moveN : move37 p ((0,1) : Cell37) = north p := by simp [move37, north, add_comm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [patch_pair]
      simp [Finset.insert_subset, hp, x_east_present mark.1.1]
    · rw [erase_pair_set, moveN]
      exact Finset.mem_erase.mpr ⟨north_ne_east p, Finset.mem_erase.mpr ⟨north_ne_self p, mark.1.2⟩⟩
    · rw [erase_pair_set, moveN]
      exact xBoth_U mark
    · rw [erase_pair_set, moveN]
      exact erase_both_grows hs mark) translate_U
  simpa [count, pairOffsets, Finset.card_pair (by decide : ((0, 0) : Cell37) ≠ (1, 0)), Nat.add_assoc] using bounds

private theorem split_X (n : ℕ) :
    count .X n = markedCount xLeftMissing n + markedCount xRightMissing n + markedCount xBoth n := by
  have first := markedCount_split (neighborhoodMark .X) north n
  have second := markedCount_split (fun s p => neighborhoodMark .X s p ∧ north p ∈ s) northEast n
  change count .X n = markedCount xLeftMissing n +
    markedCount (fun s p => neighborhoodMark .X s p ∧ north p ∈ s) n at first
  change markedCount (fun s p => neighborhoodMark .X s p ∧ north p ∈ s) n =
    markedCount xRightMissing n + markedCount xBoth n at second
  linarith

private theorem eastMissing_reflects (s : Shape37) (p : Cell37) (h : eastMissing s p) :
    isGMark (reflectShape s) (mirror p) := by
  have western : ((mirror p).1 - 1, (mirror p).2) ∈ reflectShape s ↔ east p ∈ s := by
    simpa [east, sub_eq_add_neg, add_comm, mirror_relative, mirror] using
      mirror_mem_reflectShape s (east p)
  have belowLeft : ((mirror p).1 - 1, (mirror p).2 - 1) ∈ reflectShape s ↔
      (p.1 + 1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg, add_comm, mirror] using
      mirror_mem_reflectShape s (p.1 + 1, p.2 - 1)
  have below : ((mirror p).1, (mirror p).2 - 1) ∈ reflectShape s ↔
      (p.1, p.2 - 1) ∈ s := by
    simpa [mirror] using mirror_mem_reflectShape s (p.1, p.2 - 1)
  have belowRight : ((mirror p).1 + 1, (mirror p).2 - 1) ∈ reflectShape s ↔
      (p.1 - 1, p.2 - 1) ∈ s := by
    simpa [sub_eq_add_neg, add_comm, mirror] using
      mirror_mem_reflectShape s (p.1 - 1, p.2 - 1)
  simp only [isGMark, isFMark, western, belowLeft, below, belowRight]
  exact ⟨h.2, h.1.2.2, h.1.2.1, h.1.1⟩

private theorem eastMissing_le_G (n : ℕ) : markedCount eastMissing n ≤ count .G n :=
  markedCount_reflect_le eastMissing isGMark eastMissing_reflects
    (fun d s p h => (isGMark_translate d p s).mpr h) n

private theorem absent_north_at_two {s : Shape37} {p : Cell37} (hs : s ∈ fixed37 1)
    (hp : p ∈ s) (mark : neighborhoodMark .X s p) : north p ∉ s := by
  intro hn
  have sub : ({p, east p, north p} : Shape37) ⊆ s := by
    exact Finset.insert_subset hp (Finset.insert_subset (x_east_present mark)
      (Finset.singleton_subset_iff.mpr hn))
  have lower := Finset.card_le_card sub
  have card := fixed37_card 1 hs
  have hp' : p ∉ ({east p, north p} : Shape37) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(east_ne_self p).symm, (north_ne_self p).symm⟩
  rw [Finset.card_insert_of_notMem hp', Finset.card_pair (north_ne_east p).symm] at lower
  omega

private theorem count_north_present_two (criterion : Shape37 → Cell37 → Prop)
    (requires : ∀ s p, criterion s p → neighborhoodMark .X s p ∧ north p ∈ s) :
    markedCount criterion 2 = 0 := by
  classical
  rw [show (2 : ℕ) = 1 + 1 by decide, marks_as_sigma]
  have empty : (fixed37 1).sigma (markedCells criterion) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hs, hm⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hp, mark⟩ := Finset.mem_filter.mp hm
    exact absent_north_at_two hs hp (requires _ _ mark).1 (requires _ _ mark).2
  rw [empty]
  norm_num

theorem count_X_le (n : ℕ) :
    count .X n ≤ delay (count .D) n + delay (delay (count .G)) n +
      delay (delay (count .U)) n := by
  rcases n with _ | _ | _ | k
  · simp [delay, count_zero]
  · simp [delay, count_zero, count_one, startsAtOne]
  · have hR := count_north_present_two xRightMissing (fun _ _ h => h.1)
    have hB := count_north_present_two xBoth (fun _ _ h => h.1)
    have hL := x_left_missing_bound 0
    simpa [split_X, hR, hB, delay, count_zero] using hL
  · rw [split_X]
    have hL := x_left_missing_bound (k+1)
    have hR := (x_right_missing_bound k).trans (eastMissing_le_G (k+1))
    have hB := x_both_bound k
    simpa [delay] using add_le_add (add_le_add hL hR) hB

private theorem Y_is_X {s : Shape37} {p : Cell37} (h : neighborhoodMark .Y s p) :
    neighborhoodMark .X s p := ⟨h.1.1, h.2⟩

private theorem Z_is_X {s : Shape37} {p : Cell37} (h : neighborhoodMark .Z s p) :
    neighborhoodMark .X s p := Y_is_X h.1

private theorem erase_pair_comm (s : Shape37) (p q : Cell37) :
    (s.erase p).erase q = (s.erase q).erase p := by
  ext r
  simp only [Finset.mem_erase]
  tauto

private theorem erase_right_grows {s : Shape37} {p : Cell37} {k : ℕ}
    (hs : s ∈ fixed37 k) (hp : p ∈ s) (mark : neighborhoodMark .X s p)
    (absent : northEast p ∉ s) : Grows {p} (s.erase (east p)) := by
  obtain ⟨_, grow⟩ := fixed37_grows k hs
  apply (grow.reroot _ hp).erase_leaf (east_ne_self p).symm
  intro q hq near
  rcases x_right_neighbors mark hq near with eq | eq
  · exact eq
  · exact (absent (eq ▸ hq)).elim

private theorem erase_left_then_right_grows {s : Shape37} {p : Cell37} {k : ℕ}
    (hs : s ∈ fixed37 k) (mark : neighborhoodMark .X s p)
    (nAbsent : north p ∉ s) (ePresent : northEast p ∈ s) :
    Grows {northEast p} ((s.erase p).erase (east p)) := by
  obtain ⟨_, grow⟩ := fixed37_grows k hs
  have first : Grows {northEast p} (s.erase p) := by
    apply (grow.reroot _ ePresent).erase_leaf (northEast_ne_self p)
    intro q hq near
    rcases x_left_neighbors mark hq near with eq | eq
    · exact eq
    · exact (nAbsent (eq ▸ hq)).elim
  apply first.erase_leaf (northEast_ne_east p)
  intro q hq near
  rcases x_right_neighbors mark (Finset.mem_erase.mp hq).2 near with eq | eq
  · exact ((Finset.mem_erase.mp hq).1 eq).elim
  · exact eq

private theorem coordinate_mem_shift (d p : Cell37) (s : Shape37) (i j : ℤ) :
    move37 (move37 d p) (i, j) ∈ translate37 d s ↔ move37 p (i, j) ∈ s := by
  rw [← move37_associate, move37_mem_translate]

private theorem translate_C (d : Cell37) (s : Shape37) (p : Cell37)
    (h : neighborhoodMark .C s p) : neighborhoodMark .C (translate37 d s) (move37 d p) := by
  have westUp : northWest (move37 d p) ∈ translate37 d s ↔ northWest p ∈ s := by
    simpa [northWest, sub_eq_add_neg] using relative_cell_mem_translate d p (-1) 1 s
  have eastUp : northEast (move37 d p) ∈ translate37 d s ↔ northEast p ∈ s := by
    simpa [northEast] using relative_cell_mem_translate d p 1 1 s
  have right : east (move37 d p) ∈ translate37 d s ↔ east p ∈ s := by
    simpa [east] using relative_cell_mem_translate d p 1 0 s
  exact ⟨⟨(isGMark_translate d p s).mpr h.1.1, fun hp => h.1.2 (right.mp hp)⟩,
    fun hp => h.2.1 (westUp.mp hp), fun hp => h.2.2 (eastUp.mp hp)⟩

private theorem translate_E (d : Cell37) (s : Shape37) (p : Cell37)
    (h : neighborhoodMark .E s p) : neighborhoodMark .E (translate37 d s) (move37 d p) := by
  have right : east (move37 d p) ∈ translate37 d s ↔ east p ∈ s := by
    simpa [east] using relative_cell_mem_translate d p 1 0 s
  exact ⟨(isGMark_translate d p s).mpr h.1, fun hp => h.2 (right.mp hp)⟩

private theorem translate_T (d : Cell37) (s : Shape37) (p : Cell37)
    (h : neighborhoodMark .T s p) : neighborhoodMark .T (translate37 d s) (move37 d p) := by
  have right : east (move37 d p) ∈ translate37 d s ↔ east p ∈ s := by
    simpa [east] using relative_cell_mem_translate d p 1 0 s
  have belowRight : southEastTwo (move37 d p) ∈ translate37 d s ↔ southEastTwo p ∈ s := by
    simpa [southEastTwo, sub_eq_add_neg] using relative_cell_mem_translate d p 2 (-1) s
  exact ⟨⟨(isGMark_translate d p s).mpr h.1.1, right.mpr h.1.2⟩,
    fun hp => h.2 (belowRight.mp hp)⟩

private theorem translate_X (d : Cell37) (s : Shape37) (p : Cell37)
    (h : neighborhoodMark .X s p) : neighborhoodMark .X (translate37 d s) (move37 d p) := by
  have rightTwo : eastTwo (move37 d p) ∈ translate37 d s ↔ eastTwo p ∈ s := by
    simpa [eastTwo] using relative_cell_mem_translate d p 2 0 s
  exact ⟨translate_T d s p h.1, fun hp => h.2 (rightTwo.mp hp)⟩

private def yRightMissing (s : Shape37) (p : Cell37) : Prop :=
  neighborhoodMark .Y s p ∧ northEast p ∉ s
private def yLeftMissing (s : Shape37) (p : Cell37) : Prop :=
  (neighborhoodMark .Y s p ∧ northEast p ∈ s) ∧ north p ∉ s
private def yBoth (s : Shape37) (p : Cell37) : Prop :=
  (neighborhoodMark .Y s p ∧ northEast p ∈ s) ∧ north p ∈ s

private def zLeftMissing (s : Shape37) (p : Cell37) : Prop :=
  neighborhoodMark .Z s p ∧ north p ∉ s
private def zRightMissing (s : Shape37) (p : Cell37) : Prop :=
  (neighborhoodMark .Z s p ∧ north p ∈ s) ∧ northEast p ∉ s
private def zBoth (s : Shape37) (p : Cell37) : Prop :=
  (neighborhoodMark .Z s p ∧ north p ∈ s) ∧ northEast p ∈ s

private theorem survives_pair {s : Shape37} {p a : Cell37} (h : a ∈ s)
    (hp : a ≠ p) (he : a ≠ east p) : a ∈ (s.erase p).erase (east p) :=
  Finset.mem_erase.mpr ⟨he, Finset.mem_erase.mpr ⟨hp, h⟩⟩

private theorem pair_subset {s : Shape37} {p : Cell37} (hp : p ∈ s)
    (he : east p ∈ s) : translate37 p pairOffsets ⊆ s := by
  rw [patch_pair]
  exact Finset.insert_subset hp (Finset.singleton_subset_iff.mpr he)

private theorem pair_source_index (k : ℕ) : k + pairOffsets.card = k + 2 := by
  simp [pairOffsets, Finset.card_pair (by decide : ((0, 0) : Cell37) ≠ (1, 0))]

private theorem erase_pair_mem_original {s : Shape37} {p a : Cell37}
    (h : a ∈ (s.erase p).erase (east p)) : a ∈ s :=
  (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2

private theorem yRightMissing_C {s : Shape37} {p : Cell37} (h : yRightMissing s p) :
    neighborhoodMark .C (s.erase (east p)) p := by
  have g := h.1.1.1.1.1
  refine ⟨⟨⟨fun hp => g.1 (Finset.mem_erase.mp hp).2, ?_⟩,
    Finset.notMem_erase _ _⟩, fun hp => h.1.1.2 (Finset.mem_erase.mp hp).2,
    fun hp => h.2 (Finset.mem_erase.mp hp).2⟩
  exact ⟨fun hp => g.2.1 (Finset.mem_erase.mp hp).2, fun hp => g.2.2.1 (Finset.mem_erase.mp hp).2,
    fun hp => g.2.2.2 (Finset.mem_erase.mp hp).2⟩

private theorem yLeftMissing_G {s : Shape37} {p : Cell37} (h : yLeftMissing s p) :
    neighborhoodMark .G ((s.erase p).erase (east p)) (northEast p) := by
  have westAnchor : ((northEast p).1 - 1, (northEast p).2) = north p := by
    apply Prod.ext <;> simp [northEast, north]
  have westDown : ((northEast p).1 - 1, (northEast p).2 - 1) = p := by
    apply Prod.ext <;> simp [northEast]
  have down : ((northEast p).1, (northEast p).2 - 1) = east p := by
    apply Prod.ext <;> simp [northEast, east]
  have rightDown : ((northEast p).1 + 1, (northEast p).2 - 1) = eastTwo p := by
    apply Prod.ext
    · simp only [northEast, eastTwo]
      omega
    · simp [northEast, eastTwo]
  simp only [neighborhoodMark, isGMark, isFMark, westAnchor, westDown, down, rightDown]
  exact ⟨fun hp => h.2 (erase_pair_mem_original hp),
    fun hp => Finset.notMem_erase p s (Finset.mem_erase.mp hp).2,
    Finset.notMem_erase _ _, fun hp => h.1.1.2 (erase_pair_mem_original hp)⟩

private theorem yBoth_T {s : Shape37} {p : Cell37} (h : yBoth s p) :
    neighborhoodMark .T ((s.erase p).erase (east p)) (north p) := by
  have westUp : ((north p).1 - 1, (north p).2) = northWest p := rfl
  have u := xBoth_U (show xBoth s p from ⟨⟨Y_is_X h.1.1, h.2⟩, h.1.2⟩)
  refine ⟨⟨⟨?_, u.1⟩, u.2.2⟩, u.2.1⟩
  rw [westUp]
  exact fun hp => h.1.1.1.2 (erase_pair_mem_original hp)

private theorem zLeftMissing_C {s : Shape37} {p : Cell37} (h : zLeftMissing s p) :
    neighborhoodMark .C (s.erase p) (east p) := by
  have d := xLeftMissing_D (show xLeftMissing s p from ⟨Z_is_X h.1, h.2⟩)
  have equ : northEast (east p) = northEastTwo p := by
    apply Prod.ext
    · simp only [northEast, east, northEastTwo]
      omega
    · rfl
  exact ⟨⟨d.1.1, d.2⟩, d.1.2, fun hp => h.1.2 (Finset.mem_erase.mp (equ ▸ hp)).2⟩

private theorem zRightMissing_E {s : Shape37} {p : Cell37} (h : zRightMissing s p) :
    neighborhoodMark .E ((s.erase p).erase (east p)) (north p) := by
  have eastAbsent := xRightMissing_east (show xRightMissing s p from
    ⟨⟨Z_is_X h.1.1, h.1.2⟩, h.2⟩)
  refine ⟨⟨?_, eastAbsent.1⟩, eastAbsent.2⟩
  exact fun hp => h.1.1.1.1.2 (erase_pair_mem_original hp)

private theorem zBoth_X {s : Shape37} {p : Cell37} (h : zBoth s p) :
    neighborhoodMark .X ((s.erase p).erase (east p)) (north p) := by
  refine ⟨yBoth_T ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, ?_⟩
  exact fun hp => h.1.1.2 (erase_pair_mem_original hp)

private theorem east_patch (p : Cell37) :
    translate37 p ({(1,0)} : Shape37) = {east p} := by
  simp [translate37, move37, east, add_comm]

private theorem anchor_NE (p : Cell37) : move37 p (1,1) = northEast p := by
  simp [move37, northEast, add_comm]

private theorem anchor_N (p : Cell37) : move37 p (0,1) = north p := by
  simp [move37, north, add_comm]

private theorem y_right_missing_bound (k : ℕ) :
    markedCount yRightMissing (k+2) ≤ count .C (k+1) := by
  have h := markedCount_delete_patch_le yRightMissing (neighborhoodMark .C) {(1,0)} (0,0) k
  have bounds := h (by
    intro s hs p hp mark
    have zeroMove : move37 p (0,0) = p := by simp [move37]
    dsimp only
    rw [east_patch, zeroMove, Finset.sdiff_singleton_eq_erase]
    have x := Y_is_X mark.1
    exact ⟨Finset.singleton_subset_iff.mpr (x_east_present x),
      Finset.mem_erase.mpr ⟨(east_ne_self p).symm, hp⟩, yRightMissing_C mark,
      erase_right_grows (by simpa using hs) hp x mark.2⟩) translate_C
  simpa [count] using bounds

private theorem y_left_missing_bound (k : ℕ) :
    markedCount yLeftMissing (k+3) ≤ count .G (k+1) := by
  have h := markedCount_delete_patch_le yLeftMissing isGMark pairOffsets (1,1) k
  have bounds := h (by
    intro s hs p hp mark
    have x := Y_is_X mark.1.1
    dsimp only
    rw [erase_pair_set, anchor_NE]
    exact ⟨pair_subset hp (x_east_present x),
      survives_pair mark.1.2 (northEast_ne_self p) (northEast_ne_east p),
      yLeftMissing_G mark, erase_left_then_right_grows hs x mark.2 mark.1.2⟩)
      (fun d s p mark => (isGMark_translate d p s).mpr mark)
  simpa only [count, neighborhoodMark, pair_source_index, Nat.add_assoc] using bounds

private theorem y_both_bound (k : ℕ) :
    markedCount yBoth (k+3) ≤ count .T (k+1) := by
  have h := markedCount_delete_patch_le yBoth (neighborhoodMark .T) pairOffsets (0,1) k
  have bounds := h (by
    intro s hs p hp mark
    have x := Y_is_X mark.1.1
    dsimp only
    rw [erase_pair_set, anchor_N]
    exact ⟨pair_subset hp (x_east_present x), survives_pair mark.2 (north_ne_self p) (north_ne_east p),
      yBoth_T mark, erase_both_grows hs ⟨⟨x, mark.2⟩, mark.1.2⟩⟩) translate_T
  simpa only [count, pair_source_index] using bounds

private theorem z_left_missing_bound (k : ℕ) :
    markedCount zLeftMissing (k+2) ≤ count .C (k+1) := by
  have h := markedCount_delete_patch_le zLeftMissing (neighborhoodMark .C) {(0,0)} (1,0) k
  have bounds := h (by
    intro s hs p hp mark
    have moveE : move37 p ((1,0) : Cell37) = east p := by simp [move37, east, add_comm]
    dsimp only
    rw [patch_single, moveE, Finset.sdiff_singleton_eq_erase]
    have x := Z_is_X mark.1
    exact ⟨Finset.singleton_subset_iff.mpr hp, Finset.mem_erase.mpr
      ⟨east_ne_self p, x_east_present x⟩, zLeftMissing_C mark,
      erase_left_grows (by simpa using hs) ⟨x, mark.2⟩⟩) translate_C
  simpa [count] using bounds

private theorem z_right_missing_bound (k : ℕ) :
    markedCount zRightMissing (k+3) ≤ count .E (k+1) := by
  have h := markedCount_delete_patch_le zRightMissing (neighborhoodMark .E) pairOffsets (0,1) k
  have bounds := h (by
    intro s hs p hp mark
    have x := Z_is_X mark.1.1
    dsimp only
    rw [erase_pair_set, anchor_N]
    refine ⟨pair_subset hp (x_east_present x), survives_pair mark.1.2 (north_ne_self p) (north_ne_east p),
      zRightMissing_E mark, ?_⟩
    rw [erase_pair_comm]
    exact erase_right_then_left_grows hs ⟨⟨x, mark.1.2⟩, mark.2⟩) translate_E
  simpa only [count, pair_source_index] using bounds

private theorem z_both_bound (k : ℕ) :
    markedCount zBoth (k+3) ≤ count .X (k+1) := by
  have h := markedCount_delete_patch_le zBoth (neighborhoodMark .X) pairOffsets (0,1) k
  have bounds := h (by
    intro s hs p hp mark
    have x := Z_is_X mark.1.1
    dsimp only
    rw [erase_pair_set, anchor_N]
    exact ⟨pair_subset hp (x_east_present x), survives_pair mark.1.2 (north_ne_self p) (north_ne_east p),
      zBoth_X mark, erase_both_grows hs ⟨⟨x, mark.1.2⟩, mark.2⟩⟩) translate_X
  simpa only [count, pair_source_index] using bounds

private theorem split_Y (n : ℕ) :
    count .Y n = markedCount yRightMissing n + markedCount yLeftMissing n + markedCount yBoth n := by
  have first := markedCount_split (neighborhoodMark .Y) northEast n
  have second := markedCount_split (fun s p => neighborhoodMark .Y s p ∧ northEast p ∈ s) north n
  change count .Y n = markedCount yRightMissing n +
    markedCount (fun s p => neighborhoodMark .Y s p ∧ northEast p ∈ s) n at first
  change markedCount (fun s p => neighborhoodMark .Y s p ∧ northEast p ∈ s) n =
    markedCount yLeftMissing n + markedCount yBoth n at second
  linarith

private theorem split_Z (n : ℕ) :
    count .Z n = markedCount zLeftMissing n + markedCount zRightMissing n + markedCount zBoth n := by
  have first := markedCount_split (neighborhoodMark .Z) north n
  have second := markedCount_split (fun s p => neighborhoodMark .Z s p ∧ north p ∈ s) northEast n
  change count .Z n = markedCount zLeftMissing n +
    markedCount (fun s p => neighborhoodMark .Z s p ∧ north p ∈ s) n at first
  change markedCount (fun s p => neighborhoodMark .Z s p ∧ north p ∈ s) n =
    markedCount zRightMissing n + markedCount zBoth n at second
  linarith

private theorem count_northEast_present_two (criterion : Shape37 → Cell37 → Prop)
    (requires : ∀ s p, criterion s p → neighborhoodMark .X s p ∧ northEast p ∈ s) :
    markedCount criterion 2 = 0 := by
  classical
  rw [show (2 : ℕ) = 1 + 1 by decide, marks_as_sigma]
  have empty : (fixed37 1).sigma (markedCells criterion) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hs, hm⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hp, mark⟩ := Finset.mem_filter.mp hm
    obtain ⟨x, up⟩ := requires _ _ mark
    have sub : ({a.2, east a.2, northEast a.2} : Shape37) ⊆ a.1 := by
      exact Finset.insert_subset hp (Finset.insert_subset (x_east_present x)
        (Finset.singleton_subset_iff.mpr up))
    have lower := Finset.card_le_card sub
    have card := fixed37_card 1 hs
    have hp' : a.2 ∉ ({east a.2, northEast a.2} : Shape37) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(east_ne_self _).symm, (northEast_ne_self _).symm⟩
    rw [Finset.card_insert_of_notMem hp', Finset.card_pair (northEast_ne_east _).symm] at lower
    omega
  rw [empty]
  norm_num

theorem count_Y_le (n : ℕ) :
    count .Y n ≤ delay (count .C) n + delay (delay (count .G)) n +
      delay (delay (count .T)) n := by
  rcases n with _ | _ | _ | k
  · simp [delay, count_zero]
  · simp [delay, count_zero, count_one, startsAtOne]
  · have hL := count_northEast_present_two yLeftMissing (fun _ _ h => ⟨Y_is_X h.1.1, h.1.2⟩)
    have hB := count_northEast_present_two yBoth (fun _ _ h => ⟨Y_is_X h.1.1, h.1.2⟩)
    simpa [split_Y, hL, hB, delay, count_zero] using y_right_missing_bound 0
  · rw [split_Y]
    simpa [delay] using add_le_add (add_le_add (y_right_missing_bound (k+1))
      (y_left_missing_bound k)) (y_both_bound k)

theorem count_Z_le (n : ℕ) :
    count .Z n ≤ delay (count .C) n + delay (delay (count .E)) n +
      delay (delay (count .X)) n := by
  rcases n with _ | _ | _ | k
  · simp [delay, count_zero]
  · simp [delay, count_zero, count_one, startsAtOne]
  · have hR := count_north_present_two zRightMissing (fun _ _ h => ⟨Z_is_X h.1.1, h.1.2⟩)
    have hB := count_north_present_two zBoth (fun _ _ h => ⟨Z_is_X h.1.1, h.1.2⟩)
    simpa [split_Z, hR, hB, delay, count_zero] using z_left_missing_bound 0
  · rw [split_Z]
    simpa [delay] using add_le_add (add_le_add (z_left_missing_bound (k+1))
      (z_right_missing_bound k)) (z_both_bound k)

end Klarner
