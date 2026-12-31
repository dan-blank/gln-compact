import ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistencePieces
import ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
import ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.UniformSizeExponent
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sx
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def DeepS4 : Prop := ∀ m : ℕ, Odd (m + 1) → ∃ O : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ),
    ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → Q.Dist σ₁ σ₂ →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧
      Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧ (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∀ (r : ℕ) (hr : r ≤ m + 1), 1 ≤ r → 2 * r < m + 1 →
        ‖ArtinGalois.KA.lowMinor s r hr‖ * ‖ArtinGalois.KA.lowMinor s⁻¹ r hr‖ ≤ C * (Q.y.q : ℝ) ^ (-(2 * e * r * (m + 1 - r) : ℝ))) ∧
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ z : Q.x.K, z ≠ 0 ∧ ∀ a b : Fin (m + 1),
        ‖z * s a b‖ ≤ C * (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val)) ∧
        ‖z⁻¹ * s⁻¹ a b‖ ≤ C * (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val))) ∧
      (∀ (x s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ a b : Fin (m + 1),
        ‖(x - 1) a b‖ ≤ C⁻¹ * (Q.x.q : ℝ) ^ (-(e : ℝ)) * (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val))) →
        Q.SplitTestFunctionOfWhittaker W₁ W₂ (x * s) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s ∧ Q.SplitTestFunctionOfWhittaker W₁ W₂ (s * x) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s) ∧
      ∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → ‖Q.SplitTestFunctionOfWhittaker W₁ W₂ s‖ ≤ C * (Q.x.q : ℝ) ^ (O * e)

def LocTestSdP2 : Prop := LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → DeepS4 →
  ∀ m : ℕ, Odd (m + 1) → ∃ O : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ C : ℝ, ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ),
    ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → (∀ z, ‖(ω z : ℂ)‖ = 1) → Q.Dist σ₁ σ₂ →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧
      (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧ SmoothW W₁ ∧ SmoothW W₂ ∧
      ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (Q.SplitTestFunctionOfWhittaker W₁ W₂) B a y ∧ B ≤ C * (Q.x.q : ℝ) ^ (O * e) ∧
        (a : ℝ) ≤ O * e + C ∧ (∀ r, y r ≤ C * (Q.x.q : ℝ) ^ (-(2 * e * r * (m + 1 - r) : ℝ))) ∧
        (∀ r, 2 * r < m + 1 → CornerLoc (Q.SplitTestFunctionOfWhittaker W₁ W₂) r (r * e + ⌈C⌉₊)) ∧
        ∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ z : Q.x.Kˣ, ∀ a b : Fin (m + 1),
          ‖((z : Q.x.K) • s) a b‖ ≤ (Q.x.q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val)) ∧
          ‖((z : Q.x.K)⁻¹ • s⁻¹) a b‖ ≤ (Q.x.q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val))

def LocalTestFunctionFinitePlaces : Prop := LocalWhittakerBounds₂ → ∀ m : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)), σ₁.SC → σ₁.Generic → σ₂.Generic → Q.Dist σ₁ σ₂ →
  ∃ C : ℝ, ∀ (χ : Q.x.Kˣ →* ℂˣ) (σ₁' σ₂' : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ → σ₁.IsDetCharacterTwist χ σ₁' →
    σ₂.IsDetCharacterTwist χ⁻¹ σ₂' → σ₂'.IsCentralCharacter ω → (∀ z, ‖(ω z : ℂ)‖ = 1) →
    ∃ W₁ ∈ σ₁'.Wh Q.D.ψ, ∃ W₂ ∈ σ₂'.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧
      (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧ SmoothW W₁ ∧ SmoothW W₂ ∧
      ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (Q.SplitTestFunctionOfWhittaker W₁ W₂) B a y ∧ B ≤ C ∧ (a : ℝ) ≤ C ∧ (∀ r, y r ≤ C) ∧
        ∀ r, 2 * r < m + 1 → CornerLoc (Q.SplitTestFunctionOfWhittaker W₁ W₂) r ⌈C⌉₊

def MemberLocalComponents : Prop := In → Tree → ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.EllipticPrimeRank.E1 →
  ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ v (h : (places k).split v), v ∈ (W0 T Tw n gc).S →
  ∃ (M : ℕ) (τ0 : Fin M → LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1) × LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)),
    (∀ j, (τ0 j).1.SC ∧ (τ0 j).1.Generic ∧ (τ0 j).2.Generic ∧ (g.Qs v h).Dist (τ0 j).1 (τ0 j).2) ∧
    ∀ i : ArtinGalois.PW.Fam Tw, ∃ σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1),
      (∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ, Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
        ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁) ∧
      σ₁.Generic ∧ σ₂.Generic ∧ (g.Qs v h).Dist σ₁ σ₂ ∧ σ₁.IsDual σ₂ ∧ (∃ ω, σ₂.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1) ∧
      (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
        (r (g.Qs v h).x (2 * n + 1) σ₁).IsTemperedParameter ∧ (r (g.Qs v h).x (2 * n + 1) σ₂).IsTemperedParameter) ∧
      (v.1 ∈ Tw.Sd → ArtinGalois.EllipticPrimeRank.Ell i.1 σ₁) ∧
      (v.1 ∉ Tw.Sd → σ₁.SC ∧ ∃ (j : Fin M) (χ : (g.Qs v h).x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ ∧ (τ0 j).1.IsDetCharacterTwist χ σ₁ ∧
        (τ0 j).2.IsDetCharacterTwist χ⁻¹ σ₂)

def YSd : Prop := (ArtinGalois.EllipticWhittakerLocal.DeepTestFunctionUniformSize → DeepS4) ∧ LocTestSdP2
def YSf : Prop := LocalTestFunctionFinitePlaces
def MemberLocalComponentsClaim : Prop := MemberLocalComponents
end ArtinGalois.AutomorphicHeckeAnalysis.Sx
