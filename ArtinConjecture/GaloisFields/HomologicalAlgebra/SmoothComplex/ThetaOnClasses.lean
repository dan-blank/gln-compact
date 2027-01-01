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

variable {S G A : Type} [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A]

variable (S G A) in
structure Setup where
  𝔹 : Base S
  u : G →* W.U
  ρ : Representation (O X) G A
  l : ℕ
  𝕏 : S → Submodule k (n → k)
  Off : Set S

end ArtinGalois.SmoothComplexQuotients
