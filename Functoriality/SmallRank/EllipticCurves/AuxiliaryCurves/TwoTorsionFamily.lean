import Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.BasisCover
import Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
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
import Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianImageOfHomomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfCharZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianQuasiRetractionOntoProperSubgroup
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Functoriality.SmallRank.Statements.AbelianSurfaces.CommutingTorsionModularity
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Logic.Embedding.Set
import Mathlib.Data.Set.Card
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NondeformingTorsionPoint
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Main02
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFamily
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UniformBigImage
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Functoriality.SmallRank.Curves.MoretBailly.LocalFields
import Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.PerfectQuotients
import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusEigenvalueRoots
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusOverSubfield
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FieldChoice
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.Descent
import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.PotentialModularity
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.DegreeOnePlaces
import Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.ProductFunctionOperator
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SignOfPole
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedInductionDatum
import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.SphericalCriterion
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueLemmas
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.CongruentSumCuspidal
import Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BaseChange
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.SplitPrimes
import Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.DeterminantHodgeTateWeights
import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FieldExtensionData
import Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.FrobeniusPowerSums
import Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Main
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.FiniteLevel
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.HilbertIrreducibility
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.BigImage
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.CyclotomicDeterminant
section
open Polynomial Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.TwoTorsionCurveFamily
open MoretBaillyTheory MoretBaillyTheory.TwistedCurvePlaneModel MoretBaillyTheory.SimpleRootsOfFibre MoretBaillyTheory.PlaneModelOfCover MoretBaillyTheory.AbsoluteGaloisTransfer ModularityOverCMFields.Y ModularityOverCMFields.TorsionCoverOpenness


def r1 (l : Fin 2 → ℕ) : ∀ i, Rep 2 (ZMod (l i)) := fun _ _ => 1

section act
variable {F : Fld} (W : WeierstrassCurve F[X]) {l : Fin 2 → ℕ}
  (hl : ∀ i, (l i).Prime) (hΔ : (gen Qb W).Δ ≠ 0) (hr : ∀ i, IsHom (Gal F) (r1 l i))

def sgH : ArithmeticGaloisGroup F Qb →* G where
  toFun := constantFieldAction
  map_one' := constantFieldAction_one
  map_mul' := constantFieldAction_mul

variable (Y : Fld) [Normal ℚ Y]

def ph : ArithmeticGaloisGroup F Qb →* Equiv.Perm (Tp (gen Qb W) l) × (Y ≃ₐ[ℚ] Y) :=
  (twistedAction₂ W (r1 l) EllipticTateModule.pointMap_additivity_holds torsionBasisReduction_holds hl hΔ hr).prod ((AlgEquiv.restrictNormalHom Y).comp sgH)

end act

variable {W : WeierstrassCurve (⊥ : Fld)[X]}

end ModularityOverCMFields.TwoTorsionCurveFamily
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule MoretBaillyTheory.LocalFieldEmbeddings
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.CurveFamilyApproximation

theorem approx (F : Fld) (hfd : FiniteDimensional ℚ F) (S : Finset (Ideal Zb)) (t : Ideal Zb → Qb)
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ∀ g ∈ AutomorphyLiftingStatement.loc F P, g (t P) = t P)
    (hd : ∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') :
    ∃ a ∈ F, ∀ P ∈ S, ∀ O, IsValuationRingOf O P → O.valuation (a - t P) < 1 := by
  have : NumberField F := nf F
  have hmx : ∀ P : S, P.1.IsMaximal := fun P => (hS P.1 P.2).1
  choose xf hxf using fun P : S => @finLoc F _ P.1 (hmx P)
  have dn : DenseRange (fun (a : F) (v : S) => algebraMap F (xf v).k a) := by
    refine wa (fun v => (xf v).k) (fun P => (hxf P).1) (fun P => ?_) ?_
    · have := hmx P
      obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (under_ne_bot F P.1)
      refine ⟨(b : F)⁻¹, ?_⟩
      have h1 := ((hxf P).2.1 b).2 hb
      have h0 : (b : F) ≠ 0 := fun h => hb0 (RingOfIntegers.coe_eq_zero_iff.1 h)
      have hp : 0 < ‖algebraMap F (xf P).k b‖ := norm_pos_iff.2 ((map_ne_zero _).2 h0)
      show 1 < ‖algebraMap F (xf P).k (b : F)⁻¹‖
      rw [map_inv₀, norm_inv]; exact one_lt_inv₀ hp |>.2 h1
    · intro P P' hne
      have hPP : P.1 ≠ P'.1 := fun h => hne (Subtype.ext h)
      have := hmx P
      have := hmx P'
      have : ¬ P.1.under (𝓞 F) ≤ P'.1.under (𝓞 F) := fun hle => by
        have e := (Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsMaximal.ne_top inferInstance) hle)
        obtain ⟨g, hg, e'⟩ := trans_primes F P.1 P'.1 e
        exact hPP (hd P.1 P.2 P'.1 P'.2 ⟨g, hg, e'⟩)
      obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 this
      refine ⟨b, fun h => hb' ?_⟩
      exact ((hxf P').2.1 b).1 (h.1 (((hxf P).2.1 b).2 hb))
  have hp : ∀ P : S, ∃ p : (xf P).k, (xf P).j (t P) = algebraMap _ _ p := fun P => by
    obtain ⟨p, e⟩ := (((hxf P).2.2.1) (t P.1)).2 (hS _ P.2).2
    exact ⟨p, e.symm⟩
  choose p hp using hp
  let U : Set (∀ v, (xf v).k) := ⋂ P : S, {w | ‖w P - p P‖ < 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun P =>
    isOpen_lt (((continuous_apply _).sub continuous_const).norm) continuous_const
  have ht : p ∈ U := Set.mem_iInter.2 fun P => by simp
  obtain ⟨a, ha⟩ := dn.exists_mem_open hU ⟨p, ht⟩
  refine ⟨a, a.2, fun P hP O hO => ?_⟩
  have hc := (hxf ⟨P, hP⟩).2.2.2 O hO ((a : Qb) - t P) (algebraMap F (xf ⟨P, hP⟩).k a - p ⟨P, hP⟩) (by
    rw [map_sub, map_sub, (xf ⟨P, hP⟩).cm a, hp ⟨P, hP⟩])
  exact hc.2 (Set.mem_iInter.1 ha ⟨P, hP⟩)

end ModularityOverCMFields.CurveFamilyApproximation
end
end
section
open scoped Matrix MatrixGroups
open CharactersWithLocalConditions AutomorphyLiftingStatement
open EllipticTateModule (IsOpenKernelHom Cen)
noncomputable section
namespace ModularityOverCMFields.CyclotomicRegularElement
open ModularityOverCMFields.U
variable {l : ℕ} [Fact l.Prime]
def cycHom (l : ℕ) [Fact l.Prime] : G →* (ZMod l)ˣ :=
  MonoidHom.mk' (fun g => EllipticTateModule.um l (EllipticTateModule.ez l g)) fun a b => by
    have : EllipticTateModule.ez l (a * b) = EllipticTateModule.ez l a * EllipticTateModule.ez l b := map_mul (cyclotomicCharacter Qb l) _ _
    rw [this, map_mul]
theorem cycHom_val (g : G) : ((cycHom l g : (ZMod l)ˣ) : ZMod l) = TotallyRealModularity.eb l g := rfl
theorem pair {k : Fld} {r : Rep 2 (ZMod l)} {s : G} (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r) (c1 : ∀ g ∈ Gal k, s * g * s⁻¹ ∈ Gal k)
    (c2 : ∀ g ∈ Gal k, s⁻¹ * g * s ∈ Gal k) :
    ∃ (H : Subgroup G) (ψ₁ ψ₂ : H →* SL(2, ZMod l)), H ≤ Gal k ∧ Function.Surjective ψ₁ ∧ Function.Surjective ψ₂ ∧
      ∀ x : H, Matrix.SpecialLinearGroup.toGL (ψ₁ x) = r x ∧ Matrix.SpecialLinearGroup.toGL (ψ₂ x) = r (s * x * s⁻¹) := by
  let H : Subgroup G := Gal k ⊓ (cycHom l).ker
  have hom := res.fz.1
  have dt : ∀ x : H, (r x).val.det = 1 := fun x => by
    rw [res.det x x.2.1, ← cycHom_val, MonoidHom.mem_ker.1 x.2.2, Units.val_one]
  let ψ : H →* SL(2, ZMod l) := MonoidHom.mk' (fun x => ⟨(r x).val, dt x⟩) fun a b => Subtype.ext (by
    show (r (a.1 * b.1)).val = (r a).val * (r b).val
    rw [hom a a.2.1 b b.2.1, Units.val_mul])
  have cH : ∀ x ∈ H, s * x * s⁻¹ ∈ H := fun x hx => ⟨c1 x hx.1, by
    show _ ∈ (cycHom l).ker
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_comm (cycHom l s), mul_inv_cancel_right]
    exact MonoidHom.mem_ker.1 hx.2⟩
  have cH' : ∀ x ∈ H, s⁻¹ * x * s ∈ H := fun x hx => ⟨c2 x hx.1, by
    show _ ∈ (cycHom l).ker
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_comm (cycHom l s)⁻¹, inv_mul_cancel_right]
    exact MonoidHom.mem_ker.1 hx.2⟩
  let c : H →* H :=
    { toFun := fun g => ⟨s * g * s⁻¹, cH g g.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have sc : Function.Surjective c := fun g => ⟨⟨s⁻¹ * g * s, cH' g g.2⟩, Subtype.ext (by simp only [c]; simp; group)⟩
  have sψ : Function.Surjective ψ := fun S => by
    obtain ⟨g, hg, e⟩ := res.full (Matrix.SpecialLinearGroup.toGL S) S.2
    have e1 : (r g).val = S.1 := by rw [e]; rfl
    have k1 : g ∈ (cycHom l).ker := by
      refine MonoidHom.mem_ker.2 (Units.ext ?_)
      rw [cycHom_val, ← res.det g hg, e1, Units.val_one]
      exact S.2
    exact ⟨⟨g, hg, k1⟩, Subtype.ext e1⟩
  exact ⟨H, ψ, ψ.comp c, inf_le_left, sψ, sψ.comp sc, fun x => ⟨Units.ext rfl, Units.ext rfl⟩⟩
theorem reg_pair (hl : 100 < l) {k : Fld} {r : Rep 2 (ZMod l)} {s : G} (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r)
    (c1 : ∀ g ∈ Gal k, s * g * s⁻¹ ∈ Gal k) (c2 : ∀ g ∈ Gal k, s⁻¹ * g * s ∈ Gal k) :
    (∀ g ∈ Gal k, ∃ a ∈ Gal k, ∃ b ∈ Gal k, g = a * b ∧ Reg (r a) ∧ Reg (r (s * a * s⁻¹)) ∧ Reg (r b) ∧
      Reg (r (s * b * s⁻¹))) ∧
    ∃ a ∈ Gal k, ¬ IsSquare ((r a).val.trace ^ 2 - 4 * (r a).val.det) ∧ Reg (r (s * a * s⁻¹)) := by
  obtain ⟨H, ψ₁, ψ₂, le, s₁, s₂, e⟩ := pair res c1 c2
  have hom := res.fz.1
  let τ := Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod l)
  have τi : Function.Injective τ := fun a b q => Subtype.ext (congrArg Units.val q)
  have τd : ∀ x, (τ x).val.det = 1 := fun x => x.2
  obtain ⟨B₀, cB₀, hB₀⟩ := nr_set τ τi 1 τd
  have cos : ∀ h : GL (Fin 2) (ZMod l), ∃ B : Finset SL(2, ZMod l), B.card ≤ 4 * l ^ 2 ∧ ∀ x, ¬ Reg ((τ x)⁻¹ * h) → x ∈ B :=
    fun h => by
      obtain ⟨B, c, m⟩ := nr_set (fun x => (τ x)⁻¹ * h) (fun a b q => τi (inv_injective (mul_right_cancel q))) h.val.det
        (fun x => by
          have i : (τ x).val.det * ((τ x)⁻¹).val.det = 1 := by
            rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
          rw [τd, one_mul] at i
          rw [Units.val_mul, Matrix.det_mul, i, one_mul])
      exact ⟨B, c, fun x q => m x (Classical.byContradiction q)⟩
  have hb : ∀ {A B C : G}, A ∈ Gal k → B ∈ Gal k → A * B = C → r B = (r A)⁻¹ * r C := fun {A B C} a b q => by
    rw [← q, hom A a B b]; group
  have card := ModularityOverCMFields.ResidualHypothesesTransfer.sl_card_ge (l := l)
  have p0 : 0 < l ^ 2 := by positivity
  have big : 17 * l ^ 2 ≤ (l - 1) * l ^ 2 := Nat.mul_le_mul_right _ (by omega)
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨B₁, d₁, h₁⟩ := cos (r g)
    obtain ⟨B₂, d₂, h₂⟩ := cos (r (s * g * s⁻¹))
    classical
    have u₁ := Finset.card_union_le B₀ B₁
    have u₂ := Finset.card_union_le B₀ B₂
    obtain ⟨x, n₁, n₂⟩ := avoidS ψ₁ ψ₂ s₁ s₂ (B₀ ∪ B₁) (B₀ ∪ B₂) (by omega)
    have aK : x.1 ∈ Gal k := le x.2
    have bK : x.1⁻¹ * g ∈ Gal k := mul_mem (inv_mem aK) hg
    have t₁ : τ (ψ₁ x) = r x := (e x).1
    have t₂ : τ (ψ₂ x) = r (s * x * s⁻¹) := (e x).2
    refine ⟨x, aK, x.1⁻¹ * g, bK, by group, ?_, ?_, ?_, ?_⟩
    · intro q
      exact n₁ (Finset.mem_union_left _ (hB₀ _ (by rw [t₁]; exact q)))
    · intro q
      exact n₂ (Finset.mem_union_left _ (hB₀ _ (by rw [t₂]; exact q)))
    · intro q
      rw [hb aK bK (by group : x.1 * (x.1⁻¹ * g) = g), ← t₁] at q
      exact n₁ (Finset.mem_union_right _ (h₁ _ fun n => n q))
    · intro q
      rw [hb (c1 _ aK) (c1 _ bK) (by group : s * x.1 * s⁻¹ * (s * (x.1⁻¹ * g) * s⁻¹) = s * g * s⁻¹), ← t₂] at q
      exact n₂ (Finset.mem_union_right _ (h₂ _ fun n => n q))
  · obtain ⟨B, cB, hB⟩ := exists_set_discriminant_not_isSquare (l := l) hl
    obtain ⟨x, n₁, n₂⟩ := avoidS ψ₁ ψ₂ s₁ s₂ B B₀ (by omega)
    have t₁ : τ (ψ₁ x) = r x := (e x).1
    have t₂ : τ (ψ₂ x) = r (s * x * s⁻¹) := (e x).2
    refine ⟨x, le x.2, ?_, fun q => n₂ (hB₀ _ (by rw [t₂]; exact q))⟩
    rw [← t₁]
    exact hB _ n₁
theorem cen_at (hl : 100 < l) {F : Fld} {P : Ideal Zb} {φ : G} {r : Rep 2 (ZMod l)} (hF : FiniteDimensional ℚ F)
    (hP : P.IsMaximal) (hφ : IsFrob F P φ) (hz : IsOpenKernelHom (loc F P) r) (u : Unram F P r) (rg : Reg (r φ)) :
    Cen (loc F P) r := fun d => by
  have two : (2 : ZMod l) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨X, hd, hc⟩ := cen_reg two (r φ) rg d
  refine ⟨X, hd, fun g hg => ?_⟩
  obtain ⟨m, e, -⟩ := EllipticTateModule.InertPlaceTraceZero.pw EllipticTateModule.ine r r hF hP hφ hz hz u u g hg
  rw [e]
  exact (Commute.pow_right hc m).eq
end ModularityOverCMFields.CyclotomicRegularElement
namespace ModularityOverCMFields.U
theorem tGen : RegularElementsGenerate := ⟨100, fun l _ hl => ⟨fun k r s cm res cj => by
    have n := (ModularityOverCMFields.FrobeniusEigenvalueRoots.p3 k cm).2.2.2.1
    exact ModularityOverCMFields.CyclotomicRegularElement.reg_pair hl res (n s cj.1) fun g hg => by
      simpa using n s⁻¹ (inv_mem cj.1) g hg,
  fun F P φ r hF hP hφ hz u rg => ModularityOverCMFields.CyclotomicRegularElement.cen_at hl hF hP hφ hz u rg⟩⟩
end ModularityOverCMFields.U
end
end
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
theorem bcL' : L.BcL :=
  L.bcL op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds LocalLanglandsCorrespondence.Top.theoremC op.bcW op.op4.op3.X2' TotallyRealModularity.baseChangeInductionTraces_holds ModularityAssembly.w0 ModularityAssembly.wt ModularityAssembly.ex
theorem modularityLiftingOverBase_of_splitLiftingStep (b : Prop) (h : SplitLiftingStep b) : ModularityLiftingOverBase b := modularity_lifting_cm_reduction b h ModularityAssembly.tmp L.quasiUnipotentInertia_holds L.fldL L.genOf bcL' (Z.localParameterDetOne_of op.op4.op3.supercuspidalCorrespondenceExists_holds) L.decomposedGenericPrimeAvoidsFinite_holds
  (ModularityAssembly.potentialModularityGaloisCMField_of_baseChange ModularityAssembly.ex) (ModularityAssembly.cmFieldConclusion_of_sphericalBaseChange ModularityAssembly.ex) imIrr
theorem tru : TrU := trU TotallyRealModularity.FontaineLaffaille.ordBox TotallyRealModularity.mdlEx TotallyRealModularity.lat RamanujanSelberg.tr RamanujanSelberg.up
end ModularityOverCMFields.U
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
theorem modLift0 (s : Lift) : ModularityLiftingWithoutRamanujan := tru.2.2 (modularityLiftingOverBase_of_splitLiftingStep False (liftOf.2.1 s))
end ModularityOverCMFields.U
