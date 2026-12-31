import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsCauchyFormula
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Residues.Torus
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {B : P.Boundary p ℂ_[p]} {d : Type} [Fintype d] [DecidableEq d]
open Disc
variable {X V : Type} [TopologicalSpace V] {D : Disc p Unit X}

variable (D) in
structure Cut (F : X → ℂ_[p]) (v : V → X) (S : Set V) (r : ℝ) where
  n : ℕ
  (Q c a : X → ℂ_[p])
  hQ : Q ∈ D.int
  hc : c ∈ D.hol
  ha : a ∈ D.hol
  near : ∀ x, ‖CauchyFormula.tt D x ^ (n + 1) - Q x‖ ≤ ‖(p : ℂ_[p])‖ * r ^ (n + 1)
  eq : ∀ x, (1 - c x * Q x) * Q x = a x * F x
  val : ∀ z, 1 - c (v z) * Q (v z) = S.indicator 1 z

variable {C : Rec.Cover p K₀ Unit} {τ₀ : Emb p K₀} {ξ : C.X} (hξ : C.IsBase (fun _ => τ₀) ξ) (k : d → ℕ) {Ψ : (d → K₀) → ℂ_[p]}
  {g : (d → C.X) → ℂ_[p]}

include hξ

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
