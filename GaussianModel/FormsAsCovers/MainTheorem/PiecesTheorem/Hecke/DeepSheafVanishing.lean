import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PencilTransport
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

theorem Stage.inf (s : Stage X B V Z υ f L) (a : u ∈ V) (b : v ∈ V) : u ⊓ v ∈ V := by simpa [neg_sup] using neg_mem (s.sup (neg_mem a) (neg_mem b))

variable (X B V Z U υ f L) in
def Nears : Prop := ∃ W ∈ Deg B, 0 ≤ W ∧ ∃ k : ℕ, ∀ n : ℕ, ∃ (s : Finset (P → ℝ)) (G : P → ℝ),
  (∀ u ∈ s, u ∈ units P ∧ u ∈ V ∧ (∀ p, 0 < Z p → u p ≤ U p) ∧ ∀ᶠ H in polars P, X.IsBig H.1 → IsPencil X H (slow u υ L) f) ∧ 0 ≤ G ∧
    (convex P).Dominates ((2 ^ (n + k) : ℝ) • B.1) G ∧ G ≤ ∑ u ∈ s, (u - υ ⊔ 0) ⊔ 0 ∧ Z - υ ⊔ 0 ≤ ((n.factorial : ℝ) ^ 2)⁻¹ • W + G

end FormsAsCovers.Summit.Hecke
