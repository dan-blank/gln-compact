import ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.StraightSimplexDeRham
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

structure IsSmoothInvariantForm (X : Setup K N) (dual : Bool) {n : ℕ} (η : X.ValuedDifferentialForm n) : Prop where
  smooth : ∀ a, ContDiffOn ℝ ∞ (η · a) X.cone
  eqv : ∀ g, ∀ x ∈ X.cone, ∀ a v, η (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = X.ρ dual g *ᵥ η x a v
  lev : ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, η x (a * u) = η x a
  scale : ∀ r : ℝ, 0 < r → ∀ x ∈ X.cone, ∀ a v, η (r • x) a (r • v) = η x a v
  basic : ∀ x ∈ X.cone, ∀ a v i, v i = x → η x a v = 0

structure SClosed (X : Setup K N) (dual : Bool) {n : ℕ} (η : X.ValuedDifferentialForm n) : Prop extends IsSmoothInvariantForm X dual η where
  closed : ∀ a, ∀ x ∈ X.cone, extDeriv (η · a) x = 0

def AreCohomologousForms (X : Setup K N) (dual : Bool) {n : ℕ} (w₁ w₂ : X.ValuedDifferentialForm n) : Prop :=
  (∀ a, ∀ x ∈ X.cone, w₁ x a = w₂ x a) ∨ ∃ (m : ℕ) (h : m + 1 = n) (β : X.ValuedDifferentialForm m), IsSmoothInvariantForm X dual β ∧
    ∀ a, ∀ x ∈ X.cone, ∀ v : Fin n → X.H, w₁ x a v - w₂ x a v = extDeriv (β · a) x (fun i => v (Fin.cast h i))


end ArtinGalois.StraightSimplexDeRham
