import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.TaylorCoefficients
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action

noncomputable section

open Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm

namespace AbsoluteGrothendieck.SenDataFromTilt.Inst

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

open Classical in
def pthRootsOfP : Finset (PadicAlgCl p) := (X ^ p - C (p : PadicAlgCl p)).roots.toFinset

variable (p) in
def pthRootsOfPField : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] ((pthRootsOfP (p := p) : Finset (PadicAlgCl p)) : Set (PadicAlgCl p))

instance pthRootsOfPField_fd : FiniteDimensional ℚ_[p] (pthRootsOfPField p) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

end AbsoluteGrothendieck.SenDataFromTilt.Inst
