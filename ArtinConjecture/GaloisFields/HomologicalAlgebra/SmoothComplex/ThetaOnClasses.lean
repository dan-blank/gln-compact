import ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.Defs
import ArtinConjecture.GaloisFields.AutomorphicForms.HermitianSpaces.ChartActions
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K TensorProduct
open scoped ComplexOrder Real Classical
namespace ArtinGalois.SmoothComplexQuotients
open ArtinGalois.T

section Base
structure Base (S : Type) where
  ok : Set S
  dim : S → ℕ
  bd : S → S →₀ ℤ

variable {S S' : Type} (𝔹 : Base S) (𝔹' : Base S') (G : Type) [Group G] [MulAction G S]

def Base.Free : Prop := ∀ (g : G), ∀ σ ∈ 𝔹.ok, g • σ = σ → g = 1

def Base.Sub (Off : Set S) : Prop := ∀ σ ∈ Off, σ ∈ 𝔹.ok → (∀ g : G, g • σ ∈ Off) ∧ ∀ τ, 𝔹.bd σ τ ≠ 0 → τ ∈ Off

def Base.prod : Base (S × S') where
  ok := 𝔹.ok ×ˢ 𝔹'.ok
  dim x := 𝔹.dim x.1 + 𝔹'.dim x.2
  bd x := (𝔹.bd x.1).mapDomain (·, x.2) + (-1 : ℤ) ^ 𝔹.dim x.1 • (𝔹'.bd x.2).mapDomain (x.1, ·)

def Base.δ {A : Type} [AddCommGroup A] (η : S → A) (σ : S) : A := (𝔹.bd σ).sum fun τ e => e • η τ

abbrev VertexList (V : Type) : Type := List V

instance mulAction_vertexList {V : Type} [MulAction G V] : MulAction G (VertexList V) where
  smul g s := List.map (g • ·) s
  one_smul s := by show List.map _ s = s; simp only [one_smul]; exact List.map_id' _
  mul_smul g h s := by 
    show List.map _ (s : List V) = List.map _ (List.map _ (s : List V))
    rw [List.map_map]; exact congrArg (fun f => List.map f (s : List V)) (funext fun x => mul_smul g h x)

def listBase {V : Type} (Small : List V → Prop) : Base (VertexList V) where
  ok := {s | s ≠ [] ∧ Small s}
  dim s := List.length s - 1
  bd s := if List.length s ≤ 1 then 0 else
    ∑ i ∈ Finset.range (List.length s), Finsupp.single (List.eraseIdx s i : List V) ((-1 : ℤ) ^ i)

end Base

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] {n n' n₁ n₂ : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {X : CMTypeData k p} (W : Herm n X)

def Match (d : ℕ) (c : Coch n X) (f : AmbientModule₄ n X) : Prop :=
  ∃ (Λ : Submodule (𝓞 k) (n → k)) (U : (n → k) → List (TChart n X)) (u : (n → k) → TChart n X) (b : AmbientModule₄ n X),
    IsCover W Λ U ∧ (∀ x, u x ∈ U x) ∧ b [] = 0 ∧ (∀ s, s ≠ [] → s.length = d → W.IsSec (s.flatMap U) (b s)) ∧
    ∀ s : List (n → k), s.length = d + 1 → ∀ z ∈ gen (s.flatMap U), c (s.map u) z - f s z = cob b s z

def RespectsMatch (m : W.ω →ₗ[O X] ω W) : Prop := ∀ (c : W.Z W.index) (f : (C W ⊤).Z W.index), Match W W.index c f →
  m (Submodule.Quotient.mk c) = Submodule.Quotient.mk f

def br : W.ω →ₗ[O X] ω W := Classical.epsilon (RespectsMatch W)

def toXω (l : ℕ) (𝕏 : Submodule k (n → k)) : W.ω →ₗ[O X] ωX W l 𝕏 := toX W l 𝕏 ∘ₗ br W

def trD (W' : Herm n' X) (l : ℕ) (M : Matrix n n' k) (𝕏 : Submodule k (n → k)) (𝕏' : Submodule k (n' → k)) (b : ℕ) :
    (D W l 𝕏).X b →ₗ[O X] (D W' l 𝕏').X b := (D W l 𝕏).map (D W' l 𝕏') (pullbackOnPairs X M) b

def evO (l : ℕ) (𝕏 : Submodule k (n → k)) : (D W l 𝕏).X 0 →ₗ[O X] O X :=
  Classical.epsilon fun m => ∀ a : (D W l 𝕏).T 0, (m (Submodule.Quotient.mk a) : ℂ) = evD n X a

abbrev IsotropicCocycles (l : ℕ) (𝕏 : Submodule k (n → k)) : Type := Subquotient₄ ((D W l 𝕏).Z W.index) ((D W l 𝕏).B W.index)
def IsotropicCocycles.inc (l : ℕ) (𝕏 : Submodule k (n → k)) : IsotropicCocycles W l 𝕏 →ₗ[O X] (D W l 𝕏).X W.index := Subquotient₄.map LinearMap.id _ _ _ _
def IsotropicCocycles.cls (l : ℕ) (𝕏 : Submodule k (n → k)) : IsotropicCocycles W l 𝕏 →ₗ[O X] ωX W l 𝕏 := Subquotient₄.map (LinearMap.fst _ _ _) _ _ _ _

variable {S G A : Type} [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A]

variable (S G A) in
structure Setup where
  𝔹 : Base S
  u : G →* W.U
  ρ : Representation (O X) G A
  l : ℕ
  𝕏 : S → Submodule k (n → k)
  Off : Set S

namespace Setup
variable {W} (E : Setup W S G A)

abbrev Cω : Type := ∀ σ : S, ωX W E.l (E.𝕏 σ) ⊗[O X] A
abbrev TensorCochains : Type := ∀ (σ : S) (b : ℕ), (D W E.l (E.𝕏 σ)).X b ⊗[O X] A

def δD (t : E.TensorCochains) (σ : S) (b : ℕ) : (D W E.l (E.𝕏 σ)).X b ⊗[O X] A :=
  (E.𝔹.bd σ).sum fun τ e => e • (trD W W E.l 1 (E.𝕏 τ) (E.𝕏 σ) b).rTensor A (t τ b)
def tensorCochainDifferential (t : E.TensorCochains) (σ : S) : ∀ b : ℕ, (D W E.l (E.𝕏 σ)).X b ⊗[O X] A
  | 0 => 0
  | b + 1 => ((D W E.l (E.𝕏 σ)).d b).rTensor A (t σ b)

structure IsLift (d : ℕ) (φ : E.Cω) (t : E.TensorCochains) : Prop where
  rel : ∀ σ ∈ E.𝔹.ok, ∀ b ≤ W.index, E.𝔹.dim σ + b = d + W.index → (σ ∈ E.Off → t σ b = 0) ∧
    ∀ g : G, t (g • σ) b = TensorProduct.map (trD W W E.l (E.u g⁻¹).1.1 (E.𝕏 σ) (E.𝕏 (g • σ)) b) (E.ρ g) (t σ b)
  top : ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d → ∃ z : IsotropicCocycles W E.l (E.𝕏 σ) ⊗[O X] A,
    (IsotropicCocycles.inc W E.l (E.𝕏 σ)).rTensor A z = t σ W.index ∧ (IsotropicCocycles.cls W E.l (E.𝕏 σ)).rTensor A z = φ σ
  liftCocycle₃ : ∀ σ ∈ E.𝔹.ok, ∀ b ≤ W.index, E.𝔹.dim σ + b = d + W.index + 1 →
    E.δD t σ b + (-1 : ℤ) ^ E.𝔹.dim σ • E.tensorCochainDifferential t σ b = 0

def IsRelTheta (d : ℕ) (φ : E.Cω) (β : S → A) : Prop := ∃ t : E.TensorCochains, E.IsLift d φ t ∧
  ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d + W.index →
    β σ = TensorProduct.lid (O X) A ((evO W E.l (E.𝕏 σ)).rTensor A (t σ 0))

def ofω (φ₀ : S → W.ω ⊗[O X] A) : E.Cω := fun σ => (toXω W E.l (E.𝕏 σ)).rTensor A (φ₀ σ)
end Setup

end ArtinGalois.SmoothComplexQuotients
