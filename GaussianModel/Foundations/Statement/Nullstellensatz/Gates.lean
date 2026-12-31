import GaussianModel.Foundations.Statement.Nullstellensatz.EliminationOfImaginaries
import GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv

namespace Gates
variable {R : Type} [Field R] {K L : Lin} [Sited K] [Sited L]

abbrev Pt := Site × Fin 3

variable (R) in
abbrev Aut := (Pt →₀ R) ≃ₗ[R] (Pt →₀ R)

def permute (π : Perm Pt) : Aut R := Finsupp.domLCongr π

def Within (S : Set Site) (γ : Aut R) : Prop := (∀ x p, p.1 ∉ S → γ x p = x p) ∧ ∀ x, (∀ p, p.1 ∈ S → x p = 0) → γ x = x

variable (R) in
def general : Subgroup (Aut R) := .closure {γ | ∃ S : Set Site, S.Finite ∧ Within S γ}

structure Represents (Γ : Subgroup (Aut R)) (Θ : Aut R → K.Sub (Unit ⊕ Unit)) : Prop where
  iso {γ} : γ ∈ Γ → IsPacking (Θ γ)
  mul {γ δ} : γ ∈ Γ → δ ∈ Γ → ∀ x y z, Sum.elim x y ∈ Θ δ → Sum.elim y z ∈ Θ γ → Sum.elim x z ∈ Θ (γ * δ)
  «on» {γ S} : γ ∈ Γ → Within S γ → On S (Θ γ)

end Gates

open Gates

end GaussianFoundations.Nullstellensatz
