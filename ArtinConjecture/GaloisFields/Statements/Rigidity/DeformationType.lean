import Mathlib
import ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks

set_option autoImplicit false

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton Filter ArtinGalois.Data
noncomputable section
namespace ArtinGalois.B8
variable {p : ℕ} [Fact p.Prime]

structure Jet (E : Cf p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra E A] : Prop where
  fin : FiniteDimensional E A
  res : ∀ a : A, ∃ e : E, a - algebraMap E A e ∈ IsLocalRing.maximalIdeal A

structure DeformationOfType (E : Cf p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra E A] (δ s : Qb) (F : Fld) {ι : Type} (Q : ℕ → FrobeniusTameData ι)
    (r0 : Rep p (OE E)) (d : ι → A) (ρ : (ℕ → G) → GL (Fin p) A) : Prop where
  model : ∃ (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* A) (ρ₀ : (ℕ → G) → GL (Fin p) A₀.R),
    (∀ o : OE E, f (algebraMap (OE E) A₀.R o) = algebraMap E A ⟨o, o.2.1⟩) ∧ LimLift p δ s F Q ρ₀ ∧
    (∀ g ∈ EventuallyGaloisSequences F, ρ g = Matrix.GeneralLinearGroup.map f (ρ₀ g)) ∧
    ∀ i, ∃ e₀, IsProj (ρ₀ fun n => (Q n).φ i) e₀ ∧ (ρ fun n => (Q n).τ i).val = 1 + (d i - 1) • e₀.map f
  red : ∀ g ∈ EventuallyGaloisSequences F, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ o : OE E,
    o - (r0 (g n)).val a b ∈ Ideal.span {(p : OE E) ^ j} ∧
    (ρ g).val a b - algebraMap E A ⟨o, o.2.1⟩ ∈ IsLocalRing.maximalIdeal A
  crys : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt E A F P fun g => ρ fun _ => g

def PolExt : Prop := ∀ (N : ℕ) (Γ : Type) [Group Γ] (η : Γ →* ℤˣ) (c : Γ) (K : Type) [Field K] (A : Type) [CommRing A]
  [IsLocalRing A] [Algebra K A] (π : A →ₐ[K] K), FiniteDimensional K A → (2 : K) ≠ 0 → η c = -1 → c * c = 1 →
  ∀ (ρ : Γ → GL (Fin N) A) (r : Γ → GL (Fin N) K),
  (∀ a b, η a = 1 → η b = 1 → ρ (a * b) = ρ a * ρ b) → IsTwistedGroupHom (fun g => η g) ⊤ r →
  (∀ g, η g = 1 → Matrix.GeneralLinearGroup.map π.toRingHom (ρ g) = r g) →
  Submodule.span K ((fun g => (r g).val) '' {g | η g = 1}) = ⊤ →
  (∃ X : GL (Fin N) A, ∀ g, η g = 1 → ρ (c * g * c) = X * inverseTranspose₆ (ρ g) * X⁻¹) →
  ∃ ρ' : Γ → GL (Fin N) A, IsTwistedGroupHom (fun g => η g) ⊤ ρ' ∧ (∀ g, η g = 1 → ρ' g = ρ g) ∧
    ∀ g, Matrix.GeneralLinearGroup.map π.toRingHom (ρ' g) = r g


end ArtinGalois.B8
