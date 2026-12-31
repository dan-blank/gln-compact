import ZilberPink.Siegel.HeightBound.PunctureStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def LinearModFour {G V : Type} [Group G] [AddCommGroup V] (y : G → V) : Prop :=
  ∀ γ, ∃ M : V →+ V, ∀ δ, y (γ * δ) = y δ + 4 • M (y δ)
def cq {p : Type} (x : p → ℤ) : p → ℚ := fun i => x i

def EscapeFromSubvariety : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (m : ℕ) (P : MvPolynomial p ℚ),
  Submonoid.closure A = ⊤ → LinearModFour y → P.totalDegree ≤ m → (∃ γ, eval (cq (y γ)) P ≠ 0) →
    ∃ γ, Word A ((m + 1) ^ Fintype.card p) γ ∧ eval (cq (y γ)) P ≠ 0
def OrbitIrreducibility : Prop := ∀ (G V : Type) [Group G] [AddCommGroup V] (y : G → V) (Φ : Finset (V →+ ℤ)), LinearModFour y →
  (∀ φ ∈ Φ, ∃ γ, φ (y γ) ≠ 0) → ∃ γ, ∀ φ ∈ Φ, φ (y γ) ≠ 0
def OrbitGeneralPosition : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (K : ℕ),
  Submonoid.closure A = ⊤ → LinearModFour y → ∃ w : Fin K → G,
    (∀ j, Word A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧ ∀ s : Finset (Fin K),
      Fintype.card p ≤ s.card → ∀ γ, cq (y γ) ∈ Submodule.span ℚ ((fun j => cq (y (w j))) '' s)
def OrbitGeneralPositionOfParts : Prop := EscapeFromSubvariety → OrbitIrreducibility → OrbitGeneralPosition
def AdjointTensorIdentities : Prop := ∀ g, (∀ γ δ : Sp g, AdjointTensor (γ * δ) = AdjointTensor γ * AdjointTensor δ) ∧ AdjointTensor (1 : Sp g) = 1 ∧
  (∀ γ : Sp g, Cong 4 γ.1 1 → DvdEntries 4 (AdjointTensor γ - 1)) ∧ (∀ x : Mat g ℤ, tR (adT x) = adT (toR (toQ x))) ∧
  (∀ x : Mat g ℝ, (adT x).map ofReal = adT (toC x)) ∧
  ∀ (R : Type) [CommRing R], (∀ (y z : MatrixTensorSquare₂ g R) A, app (y * z) A = app y (app z A)) ∧
    (∀ y z : MatrixTensorSquare₂ g R, (∀ A, app y A = app z A) → y = z) ∧ (∀ x A : Mat g R, app (adT x) A = x * A - A * x) ∧
    (∀ (γ : Sp g) (A : Mat g R), app ((AdjointTensor γ).map (Int.cast : ℤ → R)) A = AdR R γ A ∧
      (AdjointTensor γ).map (Int.cast : ℤ → R) * adT A = adT (AdR R γ A) * (AdjointTensor γ).map (Int.cast : ℤ → R)) ∧
    (∃ φ : Mat g R →ₗ[R] MatrixTensorSquare₂ g R, ∀ x, φ x = adT x) ∧
    (∀ x y : Mat g R, adT (x * y - y * x) = adT x * adT y - adT y * adT x) ∧
    ∀ a : Mat g R, a * a = -1 → AdTensorDifference a a * (AdTensorDifference a a ^ 2 + 4) * (AdTensorDifference a a ^ 2 + 16) = 0
def CongruentFormsTraceBound : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (θ φ : Module.End ℝ V)
  (n : ℕ) (x : Fin n → V) (N : ℝ) (G A : Matrix (Fin n) (Fin n) ℝ), (∀ u w, Q u (θ w) = Q w (θ u)) →
  (∀ u, u ≠ 0 → 0 < Q u (θ u)) → θ * φ = φ * θ → (∀ u, Q (φ u) (θ (φ u)) ≤ N * Q u (θ u)) → LinearIndependent ℝ x →
  (∀ i, θ (x i) ∈ Submodule.span ℝ (Set.range x)) → (∀ i j, G i j = Q (x i) (x j) ∧ A i j = Q (φ (x i)) (φ (x j))) →
  (∀ i, φ (x i) = 0) ∨ ((G.adjugate * A).trace ≠ 0 ∧ |(G.adjugate * A).trace| ≤ n * N * |G.det|)
def SymplecticTensorSquare (g : ℕ) (R : Type) [CommRing R] : MatrixTensorSquare₂ g R := kroneckerMap (· * ·) (J (Fin g) R) (J (Fin g) R)
def bT {R : Type} [CommRing R] (y z : MatrixTensorSquare₂ g R) : R := (y * SymplecticTensorSquare g R * zᵀ * SymplecticTensorSquare g R).trace
def thT (a : Mat g ℝ) : Module.End ℝ (MatrixTensorSquare₂ g ℝ) := 1 + (1 / 24 : ℝ) • (AdTensorDifference a a ^ 2 * (AdTensorDifference a a ^ 2 + 16))
def TensorPosDefForm : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ siegel g, ∃ H : MatrixTensorSquare₂ g ℝ, H.PosDef ∧
  (∀ y z, bT y (thT (cx τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, Bd B (cx τ) → Bd (B ^ 2) H ∧ Bd (B ^ 2) H⁻¹) ∧
  ∀ A B : Mat g ℝ, (fun p : SymplecticIndex g × SymplecticIndex g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * cx τ * B * cx τ * J (Fin g) ℝ).trace
def TensorPosDefFormOfParts : Prop := L1 → AdjointTensorIdentities → TensorPosDefForm
def TensorProjectorBound : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, Nor 𝔩 τ → IsProj 𝔩 N v → AdTensorDifference (cx τ) (cx τ) (tR v) = 0 ∧
  (∀ y, bT (y * tR v - tR v * y) (thT (cx τ) (y * tR v - tR v * y)) ≤ 4 * N ^ 2 * bT y (thT (cx τ) y)) ∧
  (∀ B, 1 ≤ B → Bd B (cx τ) → Bd (C * N * B ^ 4) v) ∧ (∀ x, AdTensorDifference x x (tR v) = 0 → x ∈ rs 𝔩.normalizer) ∧
  ∀ (α : Sp g) 𝔩', IsConjugateLieAlgebra (toQ α.1) 𝔩 𝔩' → IsProj 𝔩' N (AdjointTensor α * v * AdjointTensor α⁻¹)
def TensorProjectorBoundOfParts : Prop := L1 → L3 → L4 → L5 → AdjointTensorIdentities → TensorPosDefForm → TensorProjectorBound
def CommutingComplexStructuresLimit : Prop := ∀ g, (∀ τ ∈ siegel g, ∀ τ' ∈ siegel g, cx τ * cx τ' = cx τ' * cx τ → τ = τ') ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯, Fam ρ 𝒯 → Fam ρ (closure 𝒯 ∩ {τ | ∀ j, τ j ∈ siegel g}) ∧
    ∀ i j (Λ : Set (MatrixTensorSquare₂ g ℤ)), (∀ γ, ∀ y ∈ Λ, AdjointTensor (ρ j γ) * y * AdjointTensor (ρ i γ)⁻¹ ∈ Λ) → ∀ τ ∈ 𝒯, ∀ y ∈ Λ,
      AdTensorDifference (cx (τ j)) (cx (τ i)) (tR y) ∈ realSpanTensor Λ → ∀ γ, AdTensorDifference (cx (τ j)) (cx (τ i)) (tR (AdjointTensor (ρ j γ) * y * AdjointTensor (ρ i γ)⁻¹)) ∈ realSpanTensor Λ
def CommutingStructuresOfParts : Prop := L1 → L2 → AdjointTensorIdentities → CommutingComplexStructuresLimit
def Core {G : Type} [Group G] (σ : G →* Sp g) (𝔥 : Lie g) (τ : Pt g) : Prop :=
  ∃ x : Mat g ℝ, IsSymplecticLie x ∧ (∀ γ, AdR ℝ (σ γ) x ∈ rs 𝔥.normalizer) ∧ x * cx τ ≠ cx τ * x
def GeneratorsBounded {G : Type} [Group G] (σ : G →* Sp g) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, Bd B (σ a).1 ∧ Bd B (σ a)⁻¹.1
end SiegelZilberPink.SiegelHeightBound
