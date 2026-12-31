import ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.ThetaOnClasses
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K TensorProduct
open scoped ComplexOrder Real Classical
namespace ArtinGalois.SmoothComplexQuotients
open ArtinGalois.T

section Defs
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] [DecidableEq n] {X : CMTypeData k p}
  {W : Herm n X} {S G A : Type} [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A] (E : Setup W S G A)
  {Bm : Type} [AddCommGroup Bm] [Module (O X) Bm] (ρB : Representation (O X) G Bm)
namespace Setup

variable (Bm) in
abbrev LCω : Type := ∀ σ : S, Bm →ₗ[O X] ωX W E.l (E.𝕏 σ) ⊗[O X] A
variable (Bm) in
abbrev HomValuedCochain : Type := ∀ (σ : S) (b : ℕ), Bm →ₗ[O X] (D W E.l (E.𝕏 σ)).X b ⊗[O X] A

structure IsHomValuedLift (d : ℕ) (φ : E.LCω Bm) (t : E.HomValuedCochain Bm) : Prop where
  rel : ∀ σ ∈ E.𝔹.ok, ∀ b ≤ W.index, E.𝔹.dim σ + b = d + W.index → (σ ∈ E.Off → t σ b = 0) ∧ ∀ g : G,
    t (g • σ) b ∘ₗ ρB g = TensorProduct.map (trD W W E.l (E.u g⁻¹).1.1 (E.𝕏 σ) (E.𝕏 (g • σ)) b) (E.ρ g) ∘ₗ t σ b
  top : ∀ x, ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d → ∃ z : IsotropicCocycles W E.l (E.𝕏 σ) ⊗[O X] A,
    (IsotropicCocycles.inc W E.l (E.𝕏 σ)).rTensor A z = t σ W.index x ∧ (IsotropicCocycles.cls W E.l (E.𝕏 σ)).rTensor A z = φ σ x
  homValuedCocycle₂ : ∀ x, ∀ σ ∈ E.𝔹.ok, ∀ b ≤ W.index, E.𝔹.dim σ + b = d + W.index + 1 →
    E.δD (fun τ b => t τ b x) σ b + (-1 : ℤ) ^ E.𝔹.dim σ • E.tensorCochainDifferential (fun τ b => t τ b x) σ b = 0

def LTheta (d : ℕ) (φ : E.LCω Bm) (β : S → Bm →ₗ[O X] A) : Prop := ∃ t : E.HomValuedCochain Bm, E.IsHomValuedLift ρB d φ t ∧
  ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d + W.index → ∀ x,
    β σ x = TensorProduct.lid (O X) A ((evO W E.l (E.𝕏 σ)).rTensor A (t σ 0 x))
end Setup
end Defs

end ArtinGalois.SmoothComplexQuotients
