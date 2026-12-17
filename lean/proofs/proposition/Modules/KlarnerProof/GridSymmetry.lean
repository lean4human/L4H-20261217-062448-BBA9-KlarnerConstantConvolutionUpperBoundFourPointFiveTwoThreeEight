import KlarnerProof.MarkedConvolutions

namespace Klarner

inductive GridSymmetry
  | identity | turnLeft | halfTurn | turnRight | mirrorX | mirrorY | swap | swapNeg
  deriving DecidableEq

def GridSymmetry.act : GridSymmetry → Cell37 → Cell37
  | .identity, p => p
  | .turnLeft, p => (-p.2, p.1)
  | .halfTurn, p => (-p.1, -p.2)
  | .turnRight, p => (p.2, -p.1)
  | .mirrorX, p => (-p.1, p.2)
  | .mirrorY, p => (p.1, -p.2)
  | .swap, p => (p.2, p.1)
  | .swapNeg, p => (-p.2, -p.1)

def GridSymmetry.inverse : GridSymmetry → GridSymmetry
  | .turnLeft => .turnRight
  | .turnRight => .turnLeft
  | g => g

theorem GridSymmetry.inverse_act (g : GridSymmetry) (p : Cell37) :
    g.inverse.act (g.act p) = p := by
  cases g <;> apply Prod.ext <;> simp [GridSymmetry.act, GridSymmetry.inverse]

theorem GridSymmetry.act_injective (g : GridSymmetry) : Function.Injective g.act :=
  Function.LeftInverse.injective g.inverse_act

theorem GridSymmetry.act_near (g : GridSymmetry) {p q : Cell37} (near : q ∈ near37 p) :
    g.act q ∈ near37 (g.act p) := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  cases g <;>
    simp only [GridSymmetry.act, near37, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at near ⊢ <;>
    omega

theorem GridSymmetry.act_move (g : GridSymmetry) (d p : Cell37) :
    g.act (move37 d p) = move37 (g.act d) (g.act p) := by
  cases g <;> apply Prod.ext <;> simp only [GridSymmetry.act, move37] <;> omega

theorem Grows.symmetry {s t : Shape37} (grow : Grows s t) (g : GridSymmetry) :
    Grows (s.image g.act) (t.image g.act) := by
  induction grow with
  | refl => exact .refl
  | insert _ hp near ih =>
    rw [Finset.image_insert]
    exact ih.insert (Finset.mem_image_of_mem _ hp) (g.act_near near)

theorem GridSymmetry.recover_relative (g : GridSymmetry) (s : Shape37) (p : Cell37) :
    (relativeShape (s.image g.act) (g.act p)).image g.inverse.act = relativeShape s p := by
  unfold relativeShape translate37
  rw [Finset.image_image, Finset.image_image]
  apply congrArg (fun f : Cell37 → Cell37 => s.image f)
  funext q
  simp only [Function.comp_apply]
  have shift : g.act (-p.1, -p.2) = (-(g.act p).1, -(g.act p).2) := by
    cases g <;> apply Prod.ext <;> simp [GridSymmetry.act]
  rw [← shift, ← g.act_move, g.inverse_act]

end Klarner
