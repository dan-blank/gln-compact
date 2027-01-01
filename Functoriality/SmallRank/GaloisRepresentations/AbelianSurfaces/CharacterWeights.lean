import Mathlib
import Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEulerCharacteristicLeadingCoefficient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.EllipticCurve.TateModule
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.LiftAlongSurjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.FinitePointsOfFinite
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.BasisAndProjectionSurjectiveTorsion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianExtensionFromGenericFibre
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTensorPower
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.IsoInvariance
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfFiniteBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Schemes.InvertibleTensorSection
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianImageOfHomomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfCharZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianQuasiRetractionOntoProperSubgroup
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.FieldTransport
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open EllipticTateModule (IsOpenKernelHom ez normOfPlaceUnder)
open AutomorphicRepresentationsGL (Hecke)
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AbelianSurfaceModularity
namespace GaloisCharacterHeckeWeights
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

lemma exIota (j : Qb →+* Ql l) (φ : Qb →+* ℂ) : ∃ ι : Ql l ≃+* ℂ, ∀ x, ι (j x) = φ x := by
  obtain ⟨ι₀⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨σ, hσ⟩ := CellEstimates.HeckeCongruences.exists_aut (A := Zb) ((ι₀ : Ql l →+* ℂ).comp (j.comp (algebraMap Zb Qb)))
    (φ.comp (algebraMap Zb Qb))
  refine ⟨ι₀.trans σ, fun x => ?_⟩
  obtain ⟨y, y0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have e := hσ ⟨y • x, hy⟩
  have e' : σ (ι₀ (j ((y : Qb) * x))) = φ ((y : Qb) * x) := by simpa [zsmul_eq_mul] using e
  simp only [map_mul, map_intCast] at e'
  exact mul_left_cancel₀ (by exact_mod_cast y0) e'

end GaloisCharacterHeckeWeights
open GaloisCharacterHeckeWeights

end AbelianSurfaceModularity
end
end
