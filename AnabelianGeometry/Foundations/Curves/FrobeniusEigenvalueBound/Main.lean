import AnabelianGeometry.Foundations.Curves.FrobeniusEigenvalueBound.GeometricField
import AnabelianGeometry.Foundations.Curves.FrobeniusEigenvalueBound.GeometricCharacters
import AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.CoprimePullback
import AnabelianGeometry.Foundations.Curves.WeilBound.Main
/-! Weil's bound for Frobenius eigenvalues on additive characters of the geometric Galois group: all inputs of `GeometricCharacters.lean` put in. -/
noncomputable section
open PadicSections PadicSections.G PadicSections.B
namespace PadicSections.G.FrobeniusEigenvalueBound

/-- Weil's theorem for curves, on the torsion of the Picard group. -/
theorem weilKillsTorsion_holds : WeilKillsTorsion :=
  LocalCurveModels.weilKillsTorsion_of w1_holds (ArtinSchreierPicard.picardTorsion_basis_of_divisible_finite PadicSections.K.ClTorDivP_main PadicSections.K.ClTorC_fin PadicSections.K.deg_principal_eq_zero)
end PadicSections.G.FrobeniusEigenvalueBound
