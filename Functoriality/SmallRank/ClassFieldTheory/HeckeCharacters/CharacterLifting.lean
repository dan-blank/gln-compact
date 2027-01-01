import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclotomicCharacterNorm
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Teichmuller
import Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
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
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.SplitPlaces
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
noncomputable section
namespace LocalCoefficients.Lift
variable {l : ℕ} [Fact l.Prime]
def rU (l : ℕ) [Fact l.Prime] : (Ol l)ˣ →* (kl l)ˣ := Units.map (IsLocalRing.residue (Ol l)).toMonoidHom
def B1 (l : ℕ) [Fact l.Prime] : Subgroup (Ql l)ˣ := (rU l).ker.map (uq l)
variable {K L : Fld} [NumberField K] [NumberField L] {le : K ≤ L} {σ : L ≃+* L}
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {ν μ : G → Ql l}
def G1 : Prop := ∀ (π : FC 1) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), π.π.IsRegularAlgebraic → ∃ ρ, IsGal0 π l ι ρ
theorem prod_zpow_embeddings_eq_finprod_local_embeddings (ι : Ql l ≃+* ℂ) (x : Pt) (b : x.Kˣ) (a : (x.k →+* ℂ) → ℤ) :
    ∏ τ : x.k →+* ℂ, (R.lAt (ι.symm.toRingHom.comp τ) (R.atF x.v b) : Ql l) ^ a τ =
      ∏ᶠ τ : ContinuousLocalEmbedding x l, τ.1 b ^ a (ι.toRingHom.comp (τ.1.comp (algebraMap x.k x.K))) := by
  have := Fintype.ofFinite (ContinuousLocalEmbedding x l)
  rw [finprod_eq_prod_of_fintype]
  refine (Fintype.prod_of_injective (fun τ : ContinuousLocalEmbedding x l => ι.toRingHom.comp (τ.1.comp (algebraMap x.k x.K)))
    (fun τ τ' h => LB.continuousLocalEmbedding_restrict_injective x (RingHom.ext fun z => ι.injective (DFunLike.congr_fun h z))) _ _
    (fun σ h => ?_) fun τ => ?_).symm
  · obtain ⟨w, τ, e⟩ := R.exists_ellAdicCharacterLocal (ι.symm.toRingHom.comp σ)
    rw [e.lAt, (R.localIdele_spec _ _).ne (by
      rintro rfl; exact h ⟨⟨τ, e.1⟩, by simp only [e.2]; ext; simp⟩), Units.val_one, map_one, _root_.one_zpow]
  · rw [R.ExtendsEmbeddingToCompletion.lAt (τ := τ.1) ⟨τ.2, by ext; simp⟩, (R.localIdele_spec _ _).self]
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
open WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {F k k' : Fld} {H : Subgroup G} {a b : G → (Ol l)ˣ} {P : Ideal Zb}
theorem eq_r1 {A : Type} [CommRing A] (ρ : Rep 1 A) : ρ = TensorProductLifting.dg fun _ g => GeneralLinearGroup.det (ρ g) :=
  funext fun g => c1_ext (by simp [TensorProductLifting.diagonalCharacters_val₂])
theorem cris_up (h : PadicHodge.cris 1 l k P (r1 a)) (fd : FiniteDimensional ℚ k') (le : k ≤ k')
    (e : ∀ g ∈ loc k' P, b g = a g) : PadicHodge.cris 1 l k' P (r1 b) := by
  simpa using cris_conj (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) (a' := b) h 1 fd (fun g hg => by simpa using gal_anti le hg.2)
    (by simpa using e)
end LocalCoefficients.Lift
end
end
