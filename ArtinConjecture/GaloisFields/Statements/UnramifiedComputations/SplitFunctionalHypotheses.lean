import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitWeight
import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSteps
import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution
open ArtinGalois.EllipticWhittakerLocal

def HasLocalSatakeParameters {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (v₀ : σ.V) (α : Multiset ℂ) : Prop :=
  α.card = n ∧ (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k v₀ = v₀) ∧ ∀ ϖ : x.Kˣ, RamanujanSelberg.Unif x.v ϖ → ∀ i ≤ n,
    (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n) ((RamanujanSelberg.blockScalarDiagonal i ϖ : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n), σ.π h.out v₀) =
      (((Real.sqrt (x.q : ℝ)) ^ (i * (n - i)) : ℝ) * α.esymm i : ℂ) • v₀

def SphOne : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (v w : σ.V), (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k v = v) →
  (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k w = w) → v ≠ 0 → ∃ c : ℂ, w = c • v

def SplitDistributionUnramified : Prop := ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k]
  [Algebra F k] (G : Glob F k) (Q : QS G) (t : Q.x.G (m + 1)), t.val.IsDiag →
  (∀ a b : Fin (m + 1), b.val = a.val + 1 →
    (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) = 1) ∧
    ∃ y : Q.x.K, ‖y‖ ≤ Q.x.q ∧ Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) ≠ 1) →
  ∃ a₀ κ : ℂ, κ ≠ 0 ∧ Q.SplitWhittakerOfTestFunction (ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t) 1 1 = κ ∧
    ∀ (c : ℂ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), c ≠ 0 →
    (∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → Φ s = c * ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t s) →
    ∀ (φ : RamanujanSelberg.G k (m + 1) → ℂ) (σ₁ : LocalCorrespondence.Irr Q.x (m + 1)),
      (∃ v : σ₁.V, v ≠ 0 ∧ ∀ g ∈ RamanujanSelberg.KO Q.x.v (m + 1), σ₁.π g v = v) → ArtinGalois.Aut.Loc Q.w φ σ₁ →
      (∃ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.IsDual σ₂) ∧ ∀ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.IsDual σ₂ →
        ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧ Q.Bv Φ σ₁ σ₂ (c * a₀ * ρ) ∧ ∀ b : ℂ, Q.Bv Φ σ₁ σ₂ b → b = c * a₀ * ρ

end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution
