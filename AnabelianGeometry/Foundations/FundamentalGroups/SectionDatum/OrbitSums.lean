import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Filter
namespace PadicSections.G.SectionDatumSenTheory
section D
def Big (l : ℕ) (C : Type) [NormedField C] : Prop :=
  IsUltrametricDist C ∧ CompleteSpace C ∧ IsAlgClosed C ∧ ‖(l : C)‖ = (l : ℝ)⁻¹
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C] {B : Type} [Field B]
structure IsTiltOf (O : ValuationSubring B) (sh : B →*₀ C) (θ : WittVector l O →+* C) : Prop where
  mem : ∀ a, a ∈ O ↔ ‖sh a‖ ≤ 1
  th : (∀ a : O, θ (WittVector.teichmuller l a) = sh a) ∧ ∀ w, ‖θ w‖ ≤ 1
  perf : Function.Bijective fun a : B => a ^ l
  sys : ∀ ξ : ℕ → C, (∀ n, ξ (n + 1) ^ l = ξ n) → ∃! a : B, ∀ n b, b ^ l ^ n = a → sh b = ξ n
  act : ∀ γ : C ≃+* C, (∀ z, ‖γ z‖ = ‖z‖) → ∃ g : B ≃+* B, ∀ a, sh (g a) = γ (sh a)
def Cls (K : Subfield B) : Prop := ∀ (P : Polynomial B) z, P ≠ 0 → (∀ i, P.coeff i ∈ K) → P.eval z = 0 → z ∈ K
variable {T : Type} [AddCommGroup T]
def IsCrossedHomOn {G : Type} [Group G] (P : G → Prop) (ρ : G → T →+ T) (c : G → T) : Prop :=
  ∀ σ τ, P σ → P τ → ρ (σ * τ) = (ρ σ).comp (ρ τ) ∧ c (σ * τ) = c σ + ρ σ (c τ)
def CocycleLiftsAlong {T' : Type} [AddCommGroup T'] (L : FinitePadicSubfield l) (ρ' : Au l → T' →+ T') (π : T' →+ T) (c : Au l → T) : Prop :=
  ∃ c', IsCrossedHomOn (IsIsometryFixingField L) ρ' c' ∧ (HoldsOnOpenSubgroup₂ fun σ => c' σ = 0) ∧ ∀ σ, IsIsometryFixingField L σ → π (c' σ) = c σ
def IsBoundedPadicSequence (x : ℕ → ℂ_[l]) : Prop := ∃ K, ∀ i, ‖x i‖ ≤ K
structure IsUltralimit₂ (U : Ultrafilter ℕ) (lm : (ℕ → ℂ_[l]) → C) : Prop where
  rng : ∀ x y, IsBoundedPadicSequence x → IsBoundedPadicSequence y → lm (x + y) = lm x + lm y ∧ lm (x * y) = lm x * lm y
  nrm : ∀ x, IsBoundedPadicSequence x → Tendsto (fun i => ‖x i‖) U (nhds ‖lm x‖)
  sur : ∀ z, ∃ x, IsBoundedPadicSequence x ∧ (∀ i, IsAlgebraic ℚ_[l] (x i)) ∧ lm x = z
  act : ∀ σ : ℕ → Au l, (∀ i, Iso (σ i)) → ∃ γ : C ≃+* C, ∀ x, IsBoundedPadicSequence x → γ (lm x) = lm fun i => σ i (x i)
end D
def ExistsTilt₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C], Big l C →
  ∃ (B : Type) (_ : Field B) (_ : CharP B l) (O : ValuationSubring B) (sh : B →*₀ C) (θ : WittVector l O →+* C), IsTiltOf O sh θ
def TiltFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B)
    (sh : B →*₀ C) (θ : WittVector l O →+* C), Big l C → IsTiltOf O sh θ →
  (∀ a b, ‖sh (a + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖) ∧ IsAlgClosed B
def Tr : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B)
    (sh : B →*₀ C) (θ : WittVector l O →+* C), Big l C → IsTiltOf O sh θ → ∀ (K : Subfield B) (ϖ : B) (w : WittVector l O),
  Cls K → sh ϖ = l → w ≠ 0 → θ w = 0 → (∀ i, (w.coeff i : B) ∈ K) → ∀ ε > (0 : ℝ), ∃ a ∈ K, ‖sh (ϖ - a)‖ ≤ ε
def Lo : Prop := ∀ (l : ℕ) [Fact l.Prime] (C T T' : Type) [NormedField C] [AddCommGroup T] [AddCommGroup T'] [Finite T] [Finite T']
    (U : Ultrafilter ℕ) (lm : (ℕ → ℂ_[l]) → C) (L : ℕ → FinitePadicSubfield l) (ρ' : Au l → T' →+ T') (π : T' →+ T) (c : ℕ → Au l → T)
    (G : Subgroup (ℕ → Au l)) (a : G →* (C ≃+* C)) (ρs : G → T' →+ T') (cs : G → T') (S : Finset C), Big l C → IsUltralimit₂ U lm →
    (∀ σ, σ ∈ G ↔ ∀ i, IsIsometryFixingField (L i) (σ i)) → (∀ g : G, ∀ x, IsBoundedPadicSequence x → a g (lm x) = lm fun i => g.1 i (x i)) →
    (∀ g : G, ∀ᶠ i in U, ρs g = ρ' (g.1 i) ∧ π (cs g) = c i (g.1 i)) → IsCrossedHomOn (fun _ => True) ρs cs →
    (∀ g, ∀ x ∈ S, a g x ∈ S) → (∀ g, (∀ x ∈ S, a g x = x) → ρs g = AddMonoidHom.id T' ∧ cs g = 0) →
  ∀ᶠ i in U, CocycleLiftsAlong (L i) ρ' π (c i)
end PadicSections.G.SectionDatumSenTheory
