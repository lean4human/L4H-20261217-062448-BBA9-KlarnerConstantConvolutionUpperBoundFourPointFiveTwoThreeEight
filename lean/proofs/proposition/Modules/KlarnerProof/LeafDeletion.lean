import KlarnerProof.BuiNeighborhoods

namespace Klarner

theorem Grows.has_neighbor {r p : Cell37} {s : Shape37}
    (grow : Grows {r} s) (hp : p ∈ s) (hne : p ≠ r) :
    ∃ q ∈ s, q ∈ near37 p := by
  induction grow with
  | refl => exact False.elim (hne (Finset.mem_singleton.mp hp))
  | @insert t a b _ ha hab ih =>
    rcases Finset.mem_insert.mp hp with h | h
    · subst p
      exact ⟨a, Finset.mem_insert_of_mem ha, near37_symm hab⟩
    · obtain ⟨q, hq, near⟩ := ih h
      exact ⟨q, Finset.mem_insert_of_mem hq, near⟩

/-- Deleting a leaf with at most one neighbor preserves edge-neighbor growth
from any other cell. -/
theorem Grows.erase_leaf {r leaf anchor : Cell37} {s : Shape37}
    (grow : Grows {r} s) (other : r ≠ leaf)
    (unique : ∀ q ∈ s, q ∈ near37 leaf → q = anchor) :
    Grows {r} (s.erase leaf) := by
  induction grow with
  | refl =>
    rw [Finset.erase_eq_of_notMem (fun h => other (Finset.mem_singleton.mp h).symm)]
    exact .refl
  | @insert t p q g hp hnear ih =>
    have trimmed := ih (fun v hv hvNear => unique v (Finset.mem_insert_of_mem hv) hvNear)
    by_cases same : q = leaf
    · subst q
      exact Eq.mpr
        (congrArg (Grows {r}) (Finset.erase_insert_eq_erase t leaf)) trimmed
    · rw [Finset.erase_insert_of_ne same]
      by_cases hroot : p = leaf
      · subst p
        obtain ⟨x, hx, hxNear⟩ := g.has_neighbor hp other.symm
        have equal := (unique _ (Finset.mem_insert_self q t) hnear).trans
          (unique _ (Finset.mem_insert_of_mem hx) hxNear).symm
        have present : q ∈ t.erase leaf := Finset.mem_erase.mpr ⟨same, equal.symm ▸ hx⟩
        simpa only [Finset.insert_eq_of_mem present] using trimmed
      · exact trimmed.insert (Finset.mem_erase.mpr ⟨hroot, hp⟩) hnear

end Klarner
