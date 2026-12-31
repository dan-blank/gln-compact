import GaussianModel.FormsAsCovers.MainTheorem.Boundary.WeakLimitNorm
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.BoundaryDecomposition
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.VanishingOperators

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open Filter Topology Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves NumberField
open Grand (HasField Fld Exponent)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Tests.Space (sup_div mem_div)
open Period.Local (euler)
open FormsAsCovers.Near.Copy (whole)

variable {P : Type} [Divisors P] {d e : ℕ} [NeZero d] {X : Summit.Model P d} {B : (convex P).Convex} {Z G D u : P → ℝ} {L : List (P → ℝ)} {R : ℝ} {Φ Θ : Operator P}

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} (special : IsSpecial Z N pr)
include special

omit special in
variable (X B u pr) in
def IsToric : Prop := ∀ δ > (0 : ℝ), ∃ (k : ℕ) (φ : Fin k → Exponent n), ∃ v ∈ (convex P).Div, 0 ≤ v ∧ X.Negligible B v ∧
  ∀ p, u p ≤ ∑ i, |(pr p).chain.val (φ i)| + v p + δ * X.weak p

variable [IsGauss (Fld n)] {b : ℝ} {f : ℤ → Lattices n N → ℝ} {g : Polynomial ℝ}

end FormsAsCovers.Summit.Boundary
