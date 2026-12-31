import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Polynomial IntermediateField
section
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
def In (V : ValuationSubring Ω) (g : Ω → Ω) : Prop := ∀ x ∈ V, V.valuation (g x - x) < 1
variable (F) in
def IsInducedByPadicInertia {p : ℕ} [Fact p.Prime] (ι : algebraicClosure F Ω →+* PadicAlgCl p) (s : Ω → Ω) : Prop := ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
  (∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1) ∧ ∀ x y : algebraicClosure F Ω, (y : Ω) = s x → ι y = σ (ι x)
variable (F) in
def Fr {q : ℕ} [Fact q.Prime] (j : algebraicClosure F Ω →+* PadicAlgCl q) (n : ℕ) (s : Ω → Ω) : Prop := 1 ≤ n ∧
  ∀ x y : algebraicClosure F Ω, (y : Ω) = s x → ‖j y‖ = ‖j x‖ ∧ (‖j x‖ ≤ 1 → ‖j y - j x ^ q ^ n‖ < 1)
end
def IsFinitelyGeneratedField (K : Type) [Field K] : Prop := ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤
def ForallFieldExtensions₂ (T : ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Prop) : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω], T F Ω
def AV (T : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], IntermediateField K Ω → Prop) : Prop :=
  ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω), Cv L ∅ → T K Ω L
def PlaceExtensionsConjugate : Prop := ForallFieldExtensions₂ fun F Ω _ _ _ => ∀ V W : ValuationSubring Ω, (V.comap (algebraMap F Ω) = W.comap (algebraMap F Ω) → ∃ g : Ω ≃ₐ[F] Ω, ∀ x, g x ∈ W ↔ x ∈ V) ∧
  ∀ g : Ω ≃ₐ[F] Ω, (∀ x, g x ∈ V ↔ x ∈ V) → ∀ x, V.valuation (g x) = V.valuation x
def KummerResolvents : Prop := ForallFieldExtensions₂ fun F Ω _ _ _ => ∀ (H : Subgroup (Ω ≃ₐ[F] Ω)) (κ : H →* Ωˣ), IsLocallyConstant κ → (∀ g h : H, g.1 (κ h) = κ h) → ∃ r ≠ 0, ∀ g : H, g.1 r = κ g * r
def TM : Prop := ∀ (Ω : Type) [Field Ω] (V : ValuationSubring Ω) (g σ : Ω ≃+* Ω) (n : ℕ) (r a b : Ω), V.valuation n = 1 → In V g → (∀ x, V.valuation (σ x) = V.valuation x) →
  (a ^ n = 1 → g a = a) ∧ (r ≠ 0 → a ^ n = 1 → b ^ n = 1 → g r = a * r → σ (g (σ.symm r)) = b * r → b = σ a)
def FiniteCharactersSeePrincipalUnits : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (u : ℤ_[p]ˣ), p ≠ 2 → u ^ (p - 1) ≠ 1 → (∀ n ≠ 0, u ^ n ≠ 1) ∧
  ∃ (m : ℕ) (κ : ℤ_[p]ˣ →* Ωˣ), IsLocallyConstant κ ∧ κ ^ p ^ m = 1 ∧ κ u ≠ 1
def FrobeniusElementsExist₂ : Prop := ForallFieldExtensions₂ fun F Ω _ _ _ => IsFinitelyGeneratedField F → (∀ (q : ℕ) [Fact q.Prime] (j : algebraicClosure F Ω →+* PadicAlgCl q), ∃ᶠ s : Ω ≃ₐ[F] Ω in nhds 1, ∃ n, Fr F j n s) ∧
  ∀ T : Finset (algebraicClosure F Ω), ∃ S : Finset ℕ, ∀ (q : ℕ) [Fact q.Prime], q ∉ S → ∃ j : algebraicClosure F Ω →+* PadicAlgCl q, ∀ c ∈ T, ‖j c‖ ≤ 1
def RatNoUnramifiedExtension₂ : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω)), (∀ (V : ValuationSubring Ω) (g : Ω ≃ₐ[ℚ] Ω), In V g → g ∈ U) → ∀ g, g ∈ U
def DL : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (V : ValuationSubring Ω), V ≠ ⊤ → ∃ (q : ℕ) (_ : Fact q.Prime) (j : algebraicClosure ℚ Ω →+* PadicAlgCl q),
  (∀ x, ‖j x‖ ≤ 1 ↔ x.1 ∈ V) ∧ ∀ g : Ω ≃ₐ[ℚ] Ω, In V g → IsInducedByPadicInertia ℚ j g
def CharacterFiniteOfFiniteOnInertia (F : Type) [Field F] : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (ψ : (Ω ≃ₐ[F] Ω) →* ℤ_[p]ˣ), p ≠ 2 → Continuous ψ →
  (∀ (ι : algebraicClosure F Ω →+* PadicAlgCl p) (s : Ω ≃ₐ[F] Ω), IsInducedByPadicInertia F ι s → ψ s ^ (p - 1) = 1) → ∀ s, ψ s ^ (p - 1) = 1
def CharacterFinitenessAuxiliary : Prop := CharacterFiniteOfFiniteOnInertia ℚ
def InvariantCharactersOnLineVanish : Prop := AV fun K Ω _ _ _ L => IsFinitelyGeneratedField K → ∀ t : Ω, L = K⟮t⟯ → ∀ (p : ℕ) [Fact p.Prime] (ψ : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ), p ≠ 2 → Continuous ψ → ∀ s ∈ Ge L, ψ s ^ (p - 1) = 1
def CharacterVanishingAuxiliary : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E] (t : E), IsFinitelyGeneratedField F → Transcendental F t → F⟮t⟯ = ⊤ → CharacterFiniteOfFiniteOnInertia F → CharacterFiniteOfFiniteOnInertia E
def InertiaAuxProperty : Prop := ∀ (K : Type) [Field K] [CharZero K], IsFinitelyGeneratedField K → ∃ F : Subfield K, FiniteDimensional F K ∧ IsFinitelyGeneratedField F ∧ CharacterFiniteOfFiniteOnInertia F
end FinitelyGeneratedFields
end ProPGrothendieck
