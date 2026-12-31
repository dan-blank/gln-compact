import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.ClassesOnModel
import GaussianModel.FormsAsCovers.MainTheorem.Transport.TameSheaves

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors)
open FormsAsCovers.Tests.Cox (ob)
open scoped Grand.GradedComplexes
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {h : Deg H} {N k : ℕ} {Z z z' v : P → ℝ}
  {σ : Stability (Y.Cx H)} {E : Y.Cx H} {t : (theory H Y).Ob → ℝ}

variable (X) in
def IsLeg (f : P → ℝ) : Prop := ∃ n φ, ∀ p, f p = max 0 (X.val n p φ)

omit [NeZero d] in
theorem IsLeg.nonneg : IsLeg X z → 0 ≤ z := fun ⟨_, _, e⟩ p => (le_max_left ..).trans (e p).ge

variable (F : IsFrame (Y.all.rich H) h (supportFrameCostConst d) σ) (N0 : 0 < N)
include F N0

end FormsAsCovers.Summit.Hecke
