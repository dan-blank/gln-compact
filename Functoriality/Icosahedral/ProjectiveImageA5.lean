import Functoriality.Icosahedral.QuinticInduction
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
open NumberField Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
def Cov (Q : Type) [Group Q] (Γ₀ : Subgroup (GL (Fin 2) ℂ)) (p₀ : Γ₀ →* Q) : Prop := Function.Surjective p₀ ∧
  (∀ c : ℂˣ, GeneralLinearGroup.scalar (Fin 2) c ∈ Γ₀) ∧ ∀ g : Γ₀, p₀ g = 1 ↔ ∃ c : ℂ, g.1.val = c • 1
def A5EmbedsInPGL2 : Prop := Nonempty (Ico (alternatingGroup (Fin 5))) ∧ ∃ Γ₀ p₀, Cov (alternatingGroup (Fin 5)) Γ₀ p₀
def TateLiftingIcosahedral : Prop := ∀ (k : Fld) [NumberField k] (Q : Type) [Group Q] [Finite Q] (Γ₀ : Subgroup (GL (Fin 2) ℂ)) (p₀ : Γ₀ →* Q) (p : Gal k →* Q),
  Nonempty (Ico Q) → Cov Q Γ₀ p₀ → Function.Surjective p → HasFiniteLevel₅ p →
  ∃ ρ : Gal k →* Mat 2 ℂ, HasFiniteLevel₅ ρ ∧ ∀ g, p g = 1 ↔ ∃ c : ℂ, ρ g = c • 1
def Gen (Γ : Type) [Group Γ] (M : Subgroup Γ) : Subring (Γ → ℂ) := Subring.closure
  {f | (∃ χ : Γ →* ℂˣ, (∀ g ∈ M, χ g = 1) ∧ f = fun g => (χ g : ℂ)) ∨
    ∃ ρ : Γ →* Mat 2 ℂ, Irred ρ ∧ (∀ g ∈ M, ρ g = 1) ∧ f = fun g => (ρ g).trace}
def IrreducibleCharactersInRing : Prop := ∀ (Γ Q : Type) [Group Γ] [Group Q] [Finite Q] (N : ℕ) (ρ : Γ →* Mat 2 ℂ) (r : Γ →* Mat N ℂ) (p : Γ →* Q),
  Function.Surjective p → Nonempty (Ico Q) → (∀ g, p g = 1 ↔ ∃ c : ℂ, ρ g = c • 1) → (∀ g, p g = 1 → ∃ c : ℂ, r g = c • 1) → Irred r →
  (ρ.ker ⊓ r.ker).FiniteIndex → (fun g => (r g).trace) ∈ Gen Γ (ρ.ker ⊓ r.ker)
end IcosahedralArtin.A
