import Target
import Mathlib.Tactic

namespace Klarner

def isFMark (s : Shape37) (p : Cell37) : Prop :=
  (p.1 - 1, p.2 - 1) ∉ s ∧
    (p.1, p.2 - 1) ∉ s ∧
    (p.1 + 1, p.2 - 1) ∉ s

def isGMark (s : Shape37) (p : Cell37) : Prop :=
  (p.1 - 1, p.2) ∉ s ∧ isFMark s p

noncomputable def markedCells (criterion : Shape37 → Cell37 → Prop) (s : Shape37) :
    Finset Cell37 := by
  classical
  exact s.filter (criterion s)

noncomputable def gMarks (s : Shape37) : Finset Cell37 :=
  markedCells isGMark s

theorem card_markedCells_split (s : Shape37)
    (criterion : Shape37 → Cell37 → Prop) (cell : Cell37 → Cell37) :
    (markedCells criterion s).card =
      (markedCells (fun shape p => criterion shape p ∧ cell p ∉ shape) s).card +
      (markedCells (fun shape p => criterion shape p ∧ cell p ∈ shape) s).card := by
  classical
  convert (Finset.card_filter_add_card_filter_not
    (s := markedCells criterion s) (p := fun p => cell p ∉ s)).symm using 2 <;>
    simp [markedCells, Finset.filter_filter]

theorem gMarks_nonempty (s : Shape37) (hs : s.Nonempty) : (gMarks s).Nonempty := by
  classical
  let y := (s.image Prod.snd).min' (hs.image Prod.snd)
  have y_mem : y ∈ s.image Prod.snd := Finset.min'_mem _ _
  obtain ⟨q, hqs, hqy⟩ := Finset.mem_image.mp y_mem
  let bottom := s.filter (fun p => p.2 = y)
  have hb : bottom.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqs, hqy⟩⟩
  let x := (bottom.image Prod.fst).min' (hb.image Prod.fst)
  have x_mem : x ∈ bottom.image Prod.fst := Finset.min'_mem _ _
  obtain ⟨p, hpb, hpx⟩ := Finset.mem_image.mp x_mem
  obtain ⟨hps, hpy⟩ := Finset.mem_filter.mp hpb
  have notBelow (z : ℤ) : (z, p.2 - 1) ∉ s := by
    intro hm
    have bound : y ≤ p.2 - 1 :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hm)
    omega
  have notLeft : (p.1 - 1, p.2) ∉ s := by
    intro hm
    have sameRow : (p.1 - 1, p.2) ∈ bottom := Finset.mem_filter.mpr ⟨hm, hpy⟩
    have bound : x ≤ p.1 - 1 :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst sameRow)
    omega
  exact ⟨p, Finset.mem_filter.mpr ⟨hps, notLeft, notBelow _, notBelow _, notBelow _⟩⟩

theorem fixed37_shape_nonempty (k : ℕ) : ∀ s ∈ fixed37 k, Finset.Nonempty s := by
  cases k with
  | zero =>
    intro s hs
    have h : s = {(0, 0)} := Finset.mem_singleton.mp hs
    simp [h]
  | succ k =>
    intro s hs
    rw [fixed37] at hs
    obtain ⟨t, ht, hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact (show (insert p t).Nonempty from ⟨p, Finset.mem_insert_self p t⟩).image _

noncomputable def markedCount (criterion : Shape37 → Cell37 → Prop) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∑ s ∈ fixed37 (n - 1), ((markedCells criterion s).card : ℝ)

noncomputable def gMarkCount (n : ℕ) : ℝ := markedCount isGMark n

theorem markedCount_split (criterion : Shape37 → Cell37 → Prop)
    (cell : Cell37 → Cell37) (n : ℕ) :
    markedCount criterion n =
      markedCount (fun shape p => criterion shape p ∧ cell p ∉ shape) n +
      markedCount (fun shape p => criterion shape p ∧ cell p ∈ shape) n := by
  by_cases hn : n = 0
  · simp [markedCount, hn]
  · simp only [markedCount, hn, ite_false, ← Finset.sum_add_distrib, ← Nat.cast_add]
    exact Finset.sum_congr rfl fun s _ => by rw [card_markedCells_split s criterion cell]

theorem f_markedCount_partition (n : ℕ) :
    markedCount isFMark n = gMarkCount n +
      markedCount (fun shape p => isFMark shape p ∧ (p.1 - 1, p.2) ∈ shape) n := by
  have h := markedCount_split isFMark (fun p => (p.1 - 1, p.2)) n
  have same : (fun shape p => isFMark shape p ∧ (p.1 - 1, p.2) ∉ shape) = isGMark := by
    funext shape p
    rw [isGMark, and_comm]
  rwa [same] at h

theorem g_markedCount_partition (n : ℕ) :
    gMarkCount n =
      markedCount (fun shape p => isGMark shape p ∧ (p.1 + 1, p.2) ∉ shape) n +
      markedCount (fun shape p => isGMark shape p ∧ (p.1 + 1, p.2) ∈ shape) n :=
  markedCount_split isGMark (fun p => (p.1 + 1, p.2)) n

theorem fixedN37_le_gMarkCount (n : ℕ) (hn : 0 < n) : fixedN37 n ≤ gMarkCount n := by
  unfold fixedN37 gMarkCount markedCount
  rw [ite_eq_right hn.ne']
  calc
    _ = ∑ _s ∈ fixed37 (n - 1), (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun s hs => by
      exact_mod_cast (Finset.card_pos.mpr (gMarks_nonempty s (fixed37_shape_nonempty _ s hs)))

theorem fixed37_nonempty (k : ℕ) : (fixed37 k).Nonempty := by
  induction k with
  | zero => exact Finset.singleton_nonempty _
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    have hsNonempty := fixed37_shape_nonempty k s hs
    let y := (s.image Prod.snd).max' (hsNonempty.image Prod.snd)
    have hy : y ∈ s.image Prod.snd := Finset.max'_mem _ _
    obtain ⟨p, hps, hpy⟩ := Finset.mem_image.mp hy
    let q : Cell37 := (p.1, p.2 + 1)
    have hq : q ∉ s := by
      intro hqs
      have hmem : p.2 + 1 ∈ s.image Prod.snd := Finset.mem_image_of_mem Prod.snd hqs
      have hle : p.2 + 1 ≤ y := Finset.le_max' _ _ hmem
      omega
    have hnear : q ∈ near37 p := by simp [q, near37]
    have hstep : insert q s ∈ step37 s := by
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨p, hps, hnear⟩, hq⟩, rfl⟩
    refine ⟨norm37 (insert q s), ?_⟩
    rw [fixed37]
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem norm37 hstep⟩

theorem fixedN37_pos (n : ℕ) : 0 < fixedN37 n := by
  unfold fixedN37
  exact_mod_cast Finset.card_pos.mpr (fixed37_nonempty (n - 1))

end Klarner
