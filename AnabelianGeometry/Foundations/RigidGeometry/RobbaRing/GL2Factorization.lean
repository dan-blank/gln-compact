import AnabelianGeometry.Foundations.RigidGeometry.RobbaRing.FrobeniusConnectionModules
import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusConnectionModule

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots AffineCurveCorrespondences

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (E : Polynomial ℤ) (a : ℕ) {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K))

def A3 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ Φ : A.M, A.π ^ 2 ∣ Φ.det → (∃ u v, IsUnit ((Φ * Φ.map A.φ) u v)) ∨ ∃ P Φ' : A.M, P.det ≠ 0 ∧ Φ * P.map A.φ = A.π • (P * Φ')
def UnitLocalizedSpan (y : HE.Cl K) (Y : Finset (kF (K := K) p)) {r : ℕ} (m : Fin r → A.Γ) : Set A.Γ := {x | ∃ (z : A.Γ) (C : ℕ), IsOverconvergentRational p E a ι y Y C z ∧ IsUnit z ∧ z * x ∈ OverconvergentSpan p E a ι y Y m}
def ForallFrameData (P : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (E : Polynomial ℤ) (_ : ℕ) (F₁ : IntermediateField K (HE.Cl K)) (_ : Set (ValuationSubring F₁)) (_ : HE.Cl K)
    (A : FrobeniusPsiRing) (_ : A.Γ →+* RamifiedWittVector p E (HE.Cl K)) (_ : A.Γ →+ A.Γ) (H : Subgroup (HE.GK K)) (_ _ : H → RamifiedWittVector p E (kF (K := K) p)), Prop) : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ =>
  ∀ (E : Polynomial ℤ) (a : ℕ) (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (y : HE.Cl K) (A : FrobeniusPsiRing) (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K))
    (d : A.Γ →+ A.Γ) (H : Subgroup (HE.GK K)) (τ δ : H → RamifiedWittVector p E (kF (K := K) p)), Eis p E → FiniteDimensional K F₁ → Set.Finite S₁ → IsPBasis₂ p F₁.toSubfield y → (∀ w, Gd F₁ S₁ w → IsIntegralPBasis p F₁.toSubfield y w) → F₁.fixingSubgroup ≤ H →
    (∀ c ∈ HE.kSet (K := K) p, c ∈ F₁ → c ^ p ^ a = c) → IsWittFrame p E (SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) a) y a A ι → IsFrobeniusCompatibleDerivation A d → P p K E a F₁ S₁ y A ι d H τ δ
def PlaceExceptionCondition {K : Type} [Field K] (F₁ : IntermediateField K (HE.Cl K)) (P : ValuationSubring (HE.Cl K) → Prop) : Prop := {v | ∃ w, w ≠ ⊤ ∧ w.comap (algebraMap F₁ (HE.Cl K)) = v ∧ ¬ P w}.Finite

def A1 : Prop := ForallFrameData fun p _ _ _ _ E a F₁ _ _ A ι _ _ τ δ => ∀ w (j j' e : ℕ) (Φ Φ' P : A.M) r, r ∈ DigitsInValuationSubring p E ι w → HasEntriesInSubring₂ A (DigitsInValuationSubring p E ι w) P → HasEntriesInSubring₂ A (DigitsInValuationSubring p E ι w) Φ' → P.det * r = A.π ^ e →
  A.π ^ j' • (Φ * P.map A.φ) = A.π ^ j • (P * Φ') → WittCochainLevelCondition p E a ι j F₁ Φ w τ δ → WittCochainLevelCondition p E a ι j' F₁ Φ' w τ δ
def A2 : Prop := ForallFrameData fun p _ _ _ _ E a F₁ _ y A ι _ _ _ _ => ∀ Y C r (m : Fin r → A.Γ), IsFiniteEtaleModel p E a ι y Y C m → ∃ R : Subring A.Γ, (R : Set A.Γ) = UnitLocalizedSpan p E a ι y Y m ∧ A.π ∈ R ∧
  (∀ x, (∃ z ∈ R, A.π ∣ x - z) ∧ (A.π * x ∈ R → x ∈ R)) ∧ ∀ x ∈ R, A.φ x ∈ R ∧ (∀ x', x * x' = 1 → x' ∈ R) ∧ PlaceExceptionCondition F₁ fun w => x ∈ DigitsInValuationSubring p E ι w
end FrobeniusConnectionModule
end G
end PadicSections
