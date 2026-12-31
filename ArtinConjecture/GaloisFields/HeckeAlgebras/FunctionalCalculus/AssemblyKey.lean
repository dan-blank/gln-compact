import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.HeckeCalculus
import ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.ClosedSpanOperatorsKey
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

def SpecOut {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type}
    (T : ι → H →L[ℂ] H) (Φ : ((ι → ℂ) → ℂ) → H →L[ℂ] H) (μ : H → Measure (ι → ℂ)) : Prop := Φ 1 = 1 ∧
  (∀ w, IsFiniteMeasure (μ w) ∧ ∀ᵐ x ∂μ w, ∀ i, ‖x i‖ ≤ ‖T i‖) ∧ ∀ m, IsBoundedMeasurable₃ m →
    (∀ w, ‖Φ m w‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ w) ∧ Φ (star m) = star (Φ m) ∧ (∀ c : ℂ, Φ (c • m) = c • Φ m) ∧
    (∀ m', IsBoundedMeasurable₃ m' → Φ (m * m') = Φ m * Φ m' ∧ Φ (m + m') = Φ m + Φ m') ∧
    (∀ i, IsBoundedMeasurable₃ (fun x => x i * m x) → Φ (fun x => x i * m x) = T i * Φ m) ∧
    ∀ A : H →L[ℂ] H, (∀ i, Commute A (T i) ∧ Commute A (star (T i))) → Commute A (Φ m)

def Ops : Prop := SpecThm → SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ Sg : Finset (RamanujanSelberg.Pl k), ∃ (ι : Type) (_ : Countable ι) (T : ι → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (π : (ι → ℂ) → Dat k)
    (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z), Measurable π ∧
    (∀ i j, Commute (T i) (T j) ∧ Commute (T i) (star (T j))) ∧
    (∀ β, IsAdelicTestFunction₂ Sg β → ∀ i, Commute (Rop β) (T i) ∧ Commute (Rop β) (star (T i))) ∧
    (∀ (β u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u) (hv : MemLp (Z.R β u) 2 (Z.μ.restrict Z.D)), IsAdelicTestFunction₂ Sg β →
      Rop β (hu.2.2.2.toLp u) = hv.toLp (Z.R β u)) ∧
    ∀ Φ μ, SpecOut T Φ μ → ∀ (u u' : RamanujanSelberg.G k r → ℂ) ν d G (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u'), Z.IsMixedSpectralMeasure Sg u u' ν d →
      IsBoundedMeasurable₃ G → ∫ x, G x * d x ∂ν = inner ℂ (hu'.2.2.2.toLp u') (Φ (G ∘ π) (hu.2.2.2.toLp u))


def FnR : Prop := SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z => ∀ Sg : Finset (RamanujanSelberg.Pl k),
  ∀ β, IsAdelicTestFunction₂ Sg β → ∃ R : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z, ∀ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u)
    (hv : MemLp (Z.R β u) 2 (Z.μ.restrict Z.D)), R (hu.2.2.2.toLp u) = hv.toLp (Z.R β u)
def SmoothingCommutesHecke : Prop := SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z => ∀ Sg : Finset (RamanujanSelberg.Pl k),
  ∀ β, IsAdelicTestFunction₂ Sg β → ∀ v ∉ Sg, ∀ (g : GL (Fin r) (v.adicCompletion k)) (u : RamanujanSelberg.G k r → ℂ), Z.L2 Sg u →
    Z.R β (RamanujanSelberg.hecke v g u) = RamanujanSelberg.hecke v g (Z.R β u)

end ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements

namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def SphericalL2Set (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) : Set (FundamentalDomainL2 Z) := {s | ∃ u, ∃ hu : Z.L2 Sg u, hu.2.2.2.toLp u = s}

theorem toLp_congr {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : f = g) : hf.toLp f = hg.toLp g := by
  subst h; rfl

end ArtinGaloisProofs.ClosedSpanOperatorsKey
