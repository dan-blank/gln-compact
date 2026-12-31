import GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FibredModel
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ProductLattices

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Filter Topology Model.Over
open FormsAsCovers.Blur.True (Polarised)
open Grand.Variety (excess)
open Submodule (span subset_span)
open QuaternionForms (Rk)
open scoped ENNReal
variable {P I K : Type} [Divisors P] {d e : ℕ} {X : Summit.Model P d} {Z : Widths X} {Q : ℕ → P → ℝ} [OpField K] {m : ℝ}
local notation "𝔽" => X.self.Fn

structure Whole.IsRegular (S : Whole X.self.C 𝔽) (Γ : (P → ℝ) → Submodule S.Φᵐᵒᵖ S.U) : Prop where
  maps {D D' s} : s ∈ X.self.secs D → ∀ ξ ∈ Γ D', S.ρ (S.x s) ξ ∈ Γ (D + D')
  odd {D} : IsConvex D → Rk (Γ D) (span _ {u ∈ Γ D | S.CommutesOff ∅ u}) = 0
  onto {L D} : IsConvex L → IsConvex D → Rk (Γ (L + (d • L + D))) (S.times (Γ (d • L + D)) (X.self.secs L)) = 0
  hull {N : Set X.F} : N.Finite → ∀ Λ > 0, excess X.k Λ N ∅ ≤ excess S.Φ Λ (S.x '' (X.self.embed '' N)) ∅

end FormsAsCovers.Summit.Robustness.Bridge
