import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part21
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FreeBasis

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
@[ext] structure TwistedSumTriple (p : ℕ) where
  x : ZMod p
  y : ZMod p
  z : ZMod p
instance lgH_mul (p : ℕ) : Mul (TwistedSumTriple p) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z - 2 * a.y * b.x⟩⟩
instance lgH_one (p : ℕ) : One (TwistedSumTriple p) := ⟨⟨0, 0, 0⟩⟩
instance lgH_inv (p : ℕ) : Inv (TwistedSumTriple p) := ⟨fun a => ⟨-a.x, -a.y, -a.z - 2 * a.y * a.x⟩⟩
instance lgH_grp (p : ℕ) : Group (TwistedSumTriple p) := Group.ofLeftAxioms
  (fun a b c => TwistedSumTriple.ext (add_assoc _ _ _) (add_assoc _ _ _) (show a.z + b.z - 2 * a.y * b.x + c.z - 2 * (a.y + b.y) * c.x = a.z + (b.z + c.z - 2 * b.y * c.x) - 2 * a.y * (b.x + c.x) by ring))
  (fun a => TwistedSumTriple.ext (zero_add _) (zero_add _) (show 0 + a.z - 2 * 0 * a.x = a.z by ring))
  (fun a => TwistedSumTriple.ext (neg_add_cancel _) (neg_add_cancel _) (show -a.z - 2 * a.y * a.x + a.z - 2 * -a.y * a.x = 0 by ring))
variable {p : ℕ} [hp : Fact p.Prime]
end ProPGrothendieck.CurveTowers.W
