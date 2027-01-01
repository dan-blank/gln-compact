import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Statement
import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Functoriality.SmallRank.Analysis.ExponentialPolynomials.MellinStrips
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsSec IsLocalFactorData pW Adm)
open DedekindConjecture (tf RightConvolution₄ n2 IsHaarFundamentalDomainSetting Pure)
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂)
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def WW (b : Bool) (k : G K n → G K n → ℂ) (z y : G K n) : ℂ := PartialWhittakerCoefficient (χb K b) 1 (fun x => PartialWhittakerCoefficient (χb K b) 1 (fun y' => k x (iT y')) y) z
def wt (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) (z y : G K n) : ℂ :=
  (C.χ₁ (adelicDet z) * √(ad z) * (C.χ₂ (adelicDet y) * √(ad y)) : ℂ) * κ (-Real.log (ad z * ad y))
def FourVectorIntegrand (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) (φ₁ φ₁' φ₂ φ₂' : G K n → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) (z y : G K n) : ℂ :=
  wt C κ z y * (PartialWhittakerCoefficient (χb K true) 1 φ₁ z * φ₁' z * Φ₁ (lr z)) * (PartialWhittakerCoefficient (χb K true) 1 φ₂ y * φ₂' y * Φ₂ (lr y))
def Lam (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) (D : Set (G K n)) (κ : ℝ → ℂ) (φ₁ φ₁' φ₂ φ₂' : G K n → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) : ℂ :=
  ∫ z in D, ∫ y in D, FourVectorIntegrand C κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ z y ∂μ ∂μ
def st (ψ : G K n → ℂ) : G K n → ℂ := ti (star ψ)
variable {T : Top K n}
end defs
end CyclicBaseChange.E.S
end
end
