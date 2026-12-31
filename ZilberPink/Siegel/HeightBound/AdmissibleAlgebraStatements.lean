import ZilberPink.Siegel.HeightBound.GeometricStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def MaximumPrincipleEstimate : Prop := ∀ (F : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → DifferentiableOn ℂ F (ball c R) →
  (∀ t ∈ closedBall c (R / 2), ‖F t‖ ≤ M) →
  (∀ m, (∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ m) → ∀ t ∈ closedBall c (R / 6), ‖F t‖ ^ 2 ≤ m * M) ∧
  ∀ Z : Finset ℂ, (∀ z ∈ Z, z ∈ closedBall c (R / 18) ∧ F z = 0) →
    ∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ M * (1 / 4) ^ Z.card
def VanishingPropagationAlongChain : Prop := ∀ (g k n : ℕ) (a b : El g) (f : SymmetricCoordinateSpace g → ℂ) (M : ℝ) (Z : Finset ℂ), a.ok → Differentiable ℂ f →
  Steps Adj k a b → (∀ w ∈ HS g, Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym w) → ‖f w‖ ≤ M) →
  (∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) → n * 2 ^ k ≤ Z.card →
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n ∧ Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym (b.β t))
def PropagationOfParts : Prop := HarnackDiscSiegel → HodgeFormComparison → ChainLengthBound → MaximumPrincipleEstimate → VanishingPropagationAlongChain
def pl3 {A : Type} [Ring A] [Algebra ℂ A] (a : A) : A := a * (a - (2 * I) • 1) * (a - (4 * I) • 1)
def mv (α : Bool → Sp g) (τ : Bool → Pt g) : Bool → Pt g := fun j => act (α j).1 (τ j)
def ChangeOfFrame : Prop := ∀ g, (∀ c₀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y : ℝ) (α : Bool → Sp g),
    Gd c₀ ρ 𝒯 A a τ₀ Y → Gd c₀ (fun j => conjugateHom₂ (α j) (ρ j)) (mv α '' 𝒯) A (a.map (actV (α false))) (mv α τ₀) (Y + 1)) ∧
  ∀ (α : Sp g), ∀ τ ∈ siegel g, (∀ Y, Small (act α.1 τ) Y → Small τ Y) ∧
    ∀ 𝔥, Adm' 𝔥 τ → ∃ 𝔥', IsConjugateLieAlgebra (toQ α.1) 𝔥 𝔥' ∧ Adm' 𝔥' (act α.1 τ)
def ChangeOfFrameOfParts : Prop := AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → L2 → LieTransportOfStructure → ChainOperations → HodgeFormComparison → ChainLengthBound → AdjointTensorIdentities → ChangeOfFrame
end SiegelZilberPink.SiegelHeightBound
