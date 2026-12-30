module
public import AbcConjecture.NumberFields.Vojta.Effective.Defs
public import AbcConjecture.NumberFields.Vojta.PolynomialModel.Statement
public import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.Statement
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Field
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module AbcNumberFields.V.FrameModel
open AbcNumberFields.SharpDiscriminant.Core (Model)
open Fintype (card)

structure Sized (g : ℕ) (X : Fibration) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSize g y (c j)) ∧ (∀ l, AlgOfSize g y (w l)) ∧ ∀ i, AlgOfSize g y (X.T i)

def IsSmallSetOfBoundedSize (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop := S.card ≤ g ∧ ∀ x ∈ S, AlgOfSize g y x

variable (G : ℕ → ℕ)

def TangentBasis : Prop := ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
  [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), gen x = ⊤ → (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → AlgebraicIndependent ℚ (x ∘ .inl) →
    ∃ der : Basis σ K (Derivation ℚ K K), Tangent ρ x fun s l => der s (x l)

end AbcNumberFields.V.EffectiveHeightInequalities.Field
