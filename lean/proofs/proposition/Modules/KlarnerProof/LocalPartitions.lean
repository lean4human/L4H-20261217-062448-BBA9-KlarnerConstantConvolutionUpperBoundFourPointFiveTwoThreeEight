import KlarnerProof.LocalNeighborhoods

namespace Klarner

structure Piece where
  kind : Neighborhood
  anchor : Cell37
  inverse : GridSymmetry
  required : Shape37
  optional : Shape37

def Piece.cells (piece : Piece) : Shape37 := piece.required ∪ piece.optional

def Piece.seed (piece : Piece) (s : Shape37) : Shape37 := piece.cells ∩ s

def Piece.place (piece : Piece) (s : Shape37) : Shape37 :=
  translate37 piece.anchor (s.image piece.inverse.act)

def Piece.orient (piece : Piece) (s : Shape37) : Shape37 := s.image piece.inverse.inverse.act

def Piece.encode (piece : Piece) (s : Shape37) : MarkedShape :=
  ⟨norm37 (piece.orient s), move37 (offset37 (piece.orient s)) (piece.inverse.inverse.act piece.anchor)⟩

def Piece.decode (piece : Piece) (marked : MarkedShape) : Shape37 :=
  piece.place (relativeShape marked.1 marked.2)

private theorem GridSymmetry.inverse_inverse (g : GridSymmetry) : g.inverse.inverse = g := by
  cases g <;> rfl

private theorem Piece.decode_encode (piece : Piece) (s : Shape37) :
    piece.decode (piece.encode s) = s := by
  unfold Piece.decode Piece.encode Piece.place Piece.orient
  rw [relativeShape_normalize]
  have h := piece.inverse.inverse.recover_relative s piece.anchor
  rw [GridSymmetry.inverse_inverse] at h
  rw [h, relativeShape_restore]

private def closeSeeds (allowed : Shape37) (anchor : Cell37) : ℕ → Shape37
  | 0 => {anchor}
  | n + 1 => (closeSeeds allowed anchor n) ∪ (((closeSeeds allowed anchor n).biUnion near37) ∩ allowed)

private theorem closeSeeds_path (allowed : Shape37) (anchor : Cell37) (ha : anchor ∈ allowed)
    (n : ℕ) {q : Cell37} (hq : q ∈ closeSeeds allowed anchor n) : CellPath allowed anchor q := by
  induction n generalizing q with
  | zero =>
    obtain rfl := Finset.mem_singleton.mp hq
    exact .refl ha
  | succ n ih =>
    rw [closeSeeds] at hq
    rcases Finset.mem_union.mp hq with h | h
    · exact ih h
    · obtain ⟨neighbors, inside⟩ := Finset.mem_inter.mp h
      obtain ⟨p, hp, near⟩ := Finset.mem_biUnion.mp neighbors
      exact (ih hp).step inside near

def Piece.connectedSeed (piece : Piece) : Prop :=
  piece.anchor ∈ piece.required ∧
    piece.required ⊆ closeSeeds piece.required piece.anchor piece.required.card ∧
    piece.optional ⊆ piece.required.biUnion near37

instance (p : Piece) : Decidable p.connectedSeed := by
  unfold Piece.connectedSeed
  infer_instance

private theorem Piece.seed_grows (piece : Piece) (h : piece.connectedSeed) (s : Shape37)
    (inside : piece.required ⊆ s) : Grows {piece.anchor} (piece.seed s) := by
  have incl : piece.required ⊆ piece.seed s := fun q hq =>
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hq, inside hq⟩
  apply grows_of_paths (incl h.1)
  intro q hq
  rcases Finset.mem_union.mp (Finset.mem_inter.mp hq).1 with hr | ho
  · exact (closeSeeds_path _ _ h.1 _ (h.2.1 hr)).mono incl
  · obtain ⟨p, hp, near⟩ := Finset.mem_biUnion.mp (h.2.2 ho)
    exact ((closeSeeds_path _ _ h.1 _ (h.2.1 hp)).mono incl).step hq near

def Piece.coversMark (piece : Piece) (excluded : Shape37) : Prop :=
  piece.place (neighborhoodPattern piece.kind).occupied ⊆ piece.required ∧
    piece.place (neighborhoodPattern piece.kind).empty ⊆ excluded

instance (p : Piece) (excluded : Shape37) : Decidable (p.coversMark excluded) := by
  unfold Piece.coversMark
  infer_instance

private theorem Piece.encode_mem (piece : Piece) (excluded s : Shape37)
    (h : piece.coversMark excluded) (required : piece.required ⊆ s)
    (disjoint : Disjoint s excluded) (ha : piece.anchor ∈ s) (grown : Grows {piece.anchor} s) :
    piece.encode s ∈ shapesWithMark (neighborhoodMark piece.kind) s.card := by
  let g := piece.inverse.inverse
  let oriented := piece.orient s
  have hAnchor : g.act piece.anchor ∈ oriented := Finset.mem_image_of_mem _ ha
  have grew : Grows {g.act piece.anchor} oriented := by
    change Grows {g.act piece.anchor} (s.image g.act)
    simpa only [Finset.image_singleton] using grown.symmetry g
  have mark : neighborhoodMark piece.kind oriented (g.act piece.anchor) := by
    apply ((marks_as_local_pattern piece.kind oriented (g.act piece.anchor)).mp ?_).2
    have eq : (relativeShape oriented (g.act piece.anchor)).image piece.inverse.act =
        relativeShape s piece.anchor := by
      have hEq := g.recover_relative s piece.anchor
      rwa [GridSymmetry.inverse_inverse] at hEq
    have same (u : Cell37) : u ∈ relativeShape oriented (g.act piece.anchor) ↔
        move37 piece.anchor (piece.inverse.act u) ∈ s := by
      rw [← mem_relativeShape, ← eq]
      constructor
      · exact Finset.mem_image_of_mem _
      · intro hm
        obtain ⟨v, hv, eqv⟩ := Finset.mem_image.mp hm
        exact (piece.inverse.act_injective eqv) ▸ hv
    refine ⟨fun u hu => (same u).mpr (required (h.1 ?_)), ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hu)
    · intro u hu hm
      have hf := h.2 (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hu))
      exact Finset.disjoint_left.mp disjoint ((same u).mp hm) hf
  have card : oriented.card = s.card :=
    Finset.card_image_of_injective _ g.act_injective
  rw [← card]
  have hpos := Finset.card_pos.mpr (show oriented.Nonempty from ⟨_, hAnchor⟩)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk, shapesWithMark]
  have hfixed := grew.mem_fixed37
  rw [hk, Nat.succ_sub_one] at hfixed
  classical
  refine Finset.mem_sigma.mpr ⟨hfixed, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_image_of_mem _ hAnchor
  · exact neighborhoodMark_keeps_translation piece.kind _ _ _ hAnchor mark

def removedBoundary (pattern : LocalPattern) (removed available : Shape37) : Prop :=
  removed ⊆ pattern.occupied ∧
    Disjoint available removed ∧
    removed.biUnion near37 ⊆ (pattern.empty ∪ removed) ∪ available

instance (pattern : LocalPattern) (removed available : Shape37) :
    Decidable (removedBoundary pattern removed available) := by
  unfold removedBoundary
  infer_instance

private theorem grow_from_retained_cells (pattern : LocalPattern) (removed available s : Shape37)
    (valid : removedBoundary pattern removed available) (hs : pattern.matches s)
    (connected : ∃ root, Grows {root} s) (seedNonempty : (available ∩ s).Nonempty) :
    Grows (available ∩ s) (s \ removed) := by
  obtain ⟨root, grow⟩ := connected
  obtain ⟨z, hz⟩ := seedNonempty
  have enlarged := (grow.reroot z (Finset.mem_inter.mp hz).2).enlarge_seed
    (Finset.singleton_subset_iff.mpr hz) (fun _ hx => (Finset.mem_inter.mp hx).2)
  apply enlarged.remove_from_seeds
    (Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp valid.2.1 (Finset.mem_inter.mp hx).1 hy)
  intro x hx y hy near
  rcases Finset.mem_union.mp (valid.2.2 (Finset.mem_biUnion.mpr ⟨x, hx, near⟩)) with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact (hs.2 _ h (Finset.mem_sdiff.mp hy).1).elim
    · exact ((Finset.mem_sdiff.mp hy).2 h).elim
  · exact Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hy).1⟩

private theorem piece_disjoint (left right : Piece)
    (apart : Disjoint left.cells right.cells) (s : Shape37) :
    Disjoint (left.seed s) (right.seed s) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ => Finset.disjoint_left.mp apart
    (Finset.mem_inter.mp h₁).1 (Finset.mem_inter.mp h₂).1

private theorem encode_grown_piece (piece : Piece) (pattern : LocalPattern)
    (s removed otherCells t : Shape37)
    (inside : piece.required ⊆ pattern.occupied)
    (hSeed : piece.connectedSeed)
    (hMark : piece.coversMark ((pattern.empty ∪ removed) ∪ otherCells))
    (hs : pattern.matches s)
    (grow : Grows (piece.seed s) t) (kept : t ⊆ s \ removed)
    (separate : Disjoint t (otherCells ∩ s)) :
    piece.encode t ∈ shapesWithMark (neighborhoodMark piece.kind) t.card := by
  have required : piece.required ⊆ s := inside.trans hs.1
  have requiredPart : piece.required ⊆ t := by
    intro x hx
    exact grow.subset (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, required hx⟩)
  have noForbidden : Disjoint t ((pattern.empty ∪ removed) ∪ otherCells) := by
    apply Finset.disjoint_left.mpr
    intro x ht hf
    have hh := Finset.mem_sdiff.mp (kept ht)
    rcases Finset.mem_union.mp hf with h | h
    · rcases Finset.mem_union.mp h with he | hr
      · exact hs.2 _ he hh.1
      · exact hh.2 hr
    · exact Finset.disjoint_left.mp separate ht (Finset.mem_inter.mpr ⟨h, hh.1⟩)
  exact piece.encode_mem _ t hMark requiredPart noForbidden (requiredPart hSeed.1)
    ((piece.seed_grows hSeed s required).trans grow)

private theorem source_connected (k : ℕ) {s : Shape37} {p : Cell37} (hs : s ∈ fixed37 k)
    (hp : p ∈ s) : ∃ r, Grows {r} (relativeShape s p) := by
  obtain ⟨r, g⟩ := fixed37_grows k hs
  refine ⟨(0,0), ?_⟩
  have moved := (g.reroot p hp).translate (-p.1, -p.2)
  change Grows (translate37 (-p.1, -p.2) {p}) (relativeShape s p) at moved
  have zero : move37 (-p.1, -p.2) p = (0,0) := by
    apply Prod.ext <;> simp [move37]
  simpa only [translate37, Finset.image_singleton, zero] using moved

private theorem relativeShape_card (s : Shape37) (p : Cell37) :
    (relativeShape s p).card = s.card :=
  Finset.card_image_of_injective _ (move37_injective _)

structure OnePiecePlan (pattern : LocalPattern) (removed : Shape37) (a : Piece) : Prop where
  inside : a.required ⊆ pattern.occupied
  connected : a.connectedSeed
  mark : a.coversMark ((pattern.empty ∪ removed) ∪ ∅)
  boundary : removedBoundary pattern removed a.cells

theorem one_piece_bound (pattern : LocalPattern) (removed : Shape37) (a : Piece)
    (certificate : OnePiecePlan pattern removed a) (k : ℕ) :
    markedCount (fun s p => pattern.matches (relativeShape s p)) (k + 1) ≤
      count a.kind (k + 1 - removed.card) := by
  apply markedCount_le_reconstruction _ _ _ _ (fun part => a.decode part ∪ removed)
  intro original horiginal p hp mark
  let s := relativeShape original p
  have rootPresent : a.anchor ∈ a.cells ∩ s :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ certificate.connected.1,
      mark.1 (certificate.inside certificate.connected.1)⟩
  have growing := grow_from_retained_cells pattern removed a.cells s
    certificate.boundary mark (source_connected k horiginal hp) ⟨_, rootPresent⟩
  have apart : Disjoint (s \ removed) ((∅ : Shape37) ∩ s) := by simp
  have encoded := encode_grown_piece a pattern s removed ∅ (s \ removed) certificate.inside
    certificate.connected certificate.mark mark growing (fun _ h => h) apart
  have hcard : (s \ removed).card = k + 1 - removed.card := by
    rw [Finset.card_sdiff_of_subset (certificate.boundary.1.trans mark.1),
      relativeShape_card, fixed37_card k horiginal]
  rw [hcard] at encoded
  refine ⟨a.encode (s \ removed), encoded, ?_⟩
  rw [Piece.decode_encode, Finset.sdiff_union_of_subset (certificate.boundary.1.trans mark.1)]

structure TwoPiecePlan (pattern : LocalPattern) (removed : Shape37) (a b : Piece) : Prop where
  leftInside : a.required ⊆ pattern.occupied
  rightInside : b.required ⊆ pattern.occupied
  apart : Disjoint a.cells b.cells
  leftConnected : a.connectedSeed
  rightConnected : b.connectedSeed
  leftMark : a.coversMark ((pattern.empty ∪ removed) ∪ b.cells)
  rightMark : b.coversMark ((pattern.empty ∪ removed) ∪ a.cells)
  boundary : removedBoundary pattern removed (a.cells ∪ b.cells)

theorem two_piece_bound (pattern : LocalPattern) (removed : Shape37) (a b : Piece)
    (certificate : TwoPiecePlan pattern removed a b) (k : ℕ) :
    markedCount (fun s p => pattern.matches (relativeShape s p)) (k + 1) ≤
      convolution (count a.kind) (count b.kind) (k + 1 - removed.card) := by
  apply markedCount_le_convolution _ _ _ _ _
    (fun left right => (a.decode left ∪ b.decode right) ∪ removed)
  intro original horiginal p hp mark
  let s := relativeShape original p
  have rootPresent : a.anchor ∈ (a.cells ∪ b.cells) ∩ s :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ certificate.leftConnected.1),
      mark.1 (certificate.leftInside certificate.leftConnected.1)⟩
  have growing := grow_from_retained_cells pattern removed (a.cells ∪ b.cells) s
    certificate.boundary mark (source_connected k horiginal hp) ⟨a.anchor, rootPresent⟩
  have splitSeeds : (a.cells ∪ b.cells) ∩ s = a.seed s ∪ b.seed s := by
    unfold Piece.seed
    rw [Finset.union_inter_distrib_right]
  rw [splitSeeds] at growing
  obtain ⟨left, right, growLeft, growRight, apart, unite⟩ :=
    growing.split_two (piece_disjoint a b certificate.apart s)
  have leftSub : left ⊆ s \ removed := unite ▸ Finset.subset_union_left
  have rightSub : right ⊆ s \ removed := unite ▸ Finset.subset_union_right
  have leftEncoded := encode_grown_piece a pattern s removed b.cells left
    certificate.leftInside certificate.leftConnected certificate.leftMark mark growLeft leftSub
    (Finset.disjoint_left.mpr fun _ hl hr => Finset.disjoint_left.mp apart hl (growRight.subset hr))
  have rightEncoded := encode_grown_piece b pattern s removed a.cells right
    certificate.rightInside certificate.rightConnected certificate.rightMark mark growRight rightSub
    (Finset.disjoint_left.mpr fun _ hr hl => Finset.disjoint_left.mp apart (growLeft.subset hl) hr)
  refine ⟨left.card, right.card, a.encode left, leftEncoded, b.encode right, rightEncoded, ?_, ?_⟩
  · rw [← Finset.card_union_of_disjoint apart, unite,
      Finset.card_sdiff_of_subset (certificate.boundary.1.trans mark.1),
      relativeShape_card, fixed37_card k horiginal]
  · rw [Piece.decode_encode, Piece.decode_encode, unite,
      Finset.sdiff_union_of_subset (certificate.boundary.1.trans mark.1)]

structure ThreePiecePlan (pattern : LocalPattern) (removed : Shape37) (a b c : Piece) : Prop where
  aInside : a.required ⊆ pattern.occupied
  bInside : b.required ⊆ pattern.occupied
  cInside : c.required ⊆ pattern.occupied
  ab : Disjoint a.cells b.cells
  ac : Disjoint a.cells c.cells
  bc : Disjoint b.cells c.cells
  aConnected : a.connectedSeed
  bConnected : b.connectedSeed
  cConnected : c.connectedSeed
  aMark : a.coversMark ((pattern.empty ∪ removed) ∪ (b.cells ∪ c.cells))
  bMark : b.coversMark ((pattern.empty ∪ removed) ∪ (a.cells ∪ c.cells))
  cMark : c.coversMark ((pattern.empty ∪ removed) ∪ (a.cells ∪ b.cells))
  boundary : removedBoundary pattern removed ((a.cells ∪ b.cells) ∪ c.cells)

theorem three_piece_bound (pattern : LocalPattern) (removed : Shape37) (a b c : Piece)
    (certificate : ThreePiecePlan pattern removed a b c) (k : ℕ) :
    markedCount (fun s p => pattern.matches (relativeShape s p)) (k + 1) ≤
      convolution (convolution (count a.kind) (count b.kind)) (count c.kind)
        (k + 1 - removed.card) := by
  apply markedCount_le_tripleConvolution _ _ _ _ _ _
    (fun x y z => ((a.decode x ∪ b.decode y) ∪ c.decode z) ∪ removed)
  intro original horiginal p hp mark
  let s := relativeShape original p
  have rootPresent : a.anchor ∈ ((a.cells ∪ b.cells) ∪ c.cells) ∩ s :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      certificate.aConnected.1)), mark.1 (certificate.aInside certificate.aConnected.1)⟩
  have growing := grow_from_retained_cells pattern removed ((a.cells ∪ b.cells) ∪ c.cells) s
    certificate.boundary mark (source_connected k horiginal hp) ⟨a.anchor, rootPresent⟩
  have splitSeeds : ((a.cells ∪ b.cells) ∪ c.cells) ∩ s = (a.seed s ∪ b.seed s) ∪ c.seed s := by
    unfold Piece.seed
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right]
  rw [splitSeeds] at growing
  obtain ⟨x, y, z, growX, growY, growZ, ab, ac, bc, unite⟩ := growing.split_three
    (piece_disjoint a b certificate.ab s) (piece_disjoint a c certificate.ac s)
    (piece_disjoint b c certificate.bc s)
  have xSub : x ⊆ s \ removed := unite ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have ySub : y ⊆ s \ removed := unite ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have zSub : z ⊆ s \ removed := unite ▸ Finset.subset_union_right
  have separate {u v w : Shape37} (apartV : Disjoint u v) (apartW : Disjoint u w)
      (b c : Piece) (gv : Grows (b.seed s) v) (gw : Grows (c.seed s) w) :
      Disjoint u ((b.cells ∪ c.cells) ∩ s) := by
    apply Finset.disjoint_left.mpr
    intro q hq hu
    obtain ⟨union, order⟩ := Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp union with hb | hc
    · exact Finset.disjoint_left.mp apartV hq (gv.subset (Finset.mem_inter.mpr ⟨hb, order⟩))
    · exact Finset.disjoint_left.mp apartW hq (gw.subset (Finset.mem_inter.mpr ⟨hc, order⟩))
  have encX := encode_grown_piece a pattern s removed (b.cells ∪ c.cells) x
    certificate.aInside certificate.aConnected certificate.aMark mark growX xSub
    (separate ab ac b c growY growZ)
  have encY := encode_grown_piece b pattern s removed (a.cells ∪ c.cells) y
    certificate.bInside certificate.bConnected certificate.bMark mark growY ySub
    (separate ab.symm bc a c growX growZ)
  have encZ := encode_grown_piece c pattern s removed (a.cells ∪ b.cells) z
    certificate.cInside certificate.cConnected certificate.cMark mark growZ zSub
    (separate ac.symm bc.symm a b growX growY)
  refine ⟨x.card, y.card, z.card, a.encode x, encX, b.encode y, encY, c.encode z, encZ, ?_, ?_⟩
  · rw [← Finset.card_union_of_disjoint ab,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac, bc⟩), unite,
      Finset.card_sdiff_of_subset (certificate.boundary.1.trans mark.1),
      relativeShape_card, fixed37_card k horiginal]
  · rw [Piece.decode_encode, Piece.decode_encode, Piece.decode_encode, unite,
      Finset.sdiff_union_of_subset (certificate.boundary.1.trans mark.1)]

end Klarner
