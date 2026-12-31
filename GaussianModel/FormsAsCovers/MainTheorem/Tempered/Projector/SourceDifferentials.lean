import GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.SourceOrders

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix

variable {n : ℕ} {κ : Type} {d j l : ℤ} {V W : κ → Forms n} {B : FormOperator n}

def made (W : κ → Forms n) : Submodule ℂ (κ → Forms n) where
  carrier := {V | ∃ A ∈ ops n, A • W = V}
  zero_mem' := ⟨0, zero_mem _, zero_smul ..⟩
  add_mem' := by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, add_mem a b, add_smul ..⟩
  smul_mem' c := by rintro _ ⟨_, a, rfl⟩; exact ⟨_, Subalgebra.smul_mem _ a c, rfl⟩

inductive Ordered (W : κ → Forms n) (l : ℤ) : (κ → Forms n) → Prop
  | of {B : FormOperator n} {V : κ → Forms n} : Deg (-l) B → V ∈ made W → Ordered W l (B • V)
  | zero : Ordered W l 0
  | add {U V : κ → Forms n} : Ordered W l U → Ordered W l V → Ordered W l (U + V)

theorem Ordered.base (t : V ∈ made W) (_ : j ≤ 0) : Ordered W j V := .of Deg.one.mono t

end FormsAsCovers.Summit.Tempered.Leaf
