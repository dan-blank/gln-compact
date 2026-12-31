import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.StrictTransformNode
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.VanishingOperators
import GaussianModel.FormsAsCovers.MainTheorem.Transport.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound Filter Topology Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests.Space (polar sup_div inf_div)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open Period.Local (euler)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Set P} {B H : (convex P).Convex} {V : AddSubgroup (P → ℝ)} {Z U υ f u v : P → ℝ}
  {L : List (P → ℝ)} {C δ : ℝ} {ξ : Tests.Poly P} {r : ℕ} {c : Class Z} {Y : X.Over}

variable (X B V Z υ f L) in
structure Stage : Prop where
  le : ∀ u ∈ V, u ∈ Deg B
  sup {u v : P → ℝ} : u ∈ V → v ∈ V → u ⊔ v ∈ V
  legs : ∃ z ∈ V, ∃ z' ∈ V, IsLeg X z ∧ IsLeg X z' ∧ z ⊓ z' = Z
  line : υ ∈ V
  lines : ∀ v ∈ υ :: L, v ∈ units P ∧ |v| ∈ Deg B ∧ v ⊔ 0 ∈ Deg B
  fibre : f ∈ Deg B ∧ IsConvex f ∧ f ⊓ Z = 0
  spare : IsSpare X

end FormsAsCovers.Summit.Hecke
