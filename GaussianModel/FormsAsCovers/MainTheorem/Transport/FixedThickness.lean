import GaussianModel.FormsAsCovers.MainTheorem.Transport.TameSheaves
import GaussianModel.FormsAsCovers.MainTheorem.Transport.FibreLayers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Set
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {K c c' : ℝ}

variable {I : Type} {H : I → (convex P).Convex} (X) (l : Filter I)

def ArePolar (h f : ∀ i, Deg (H i)) : Prop := ∀ w > (0 : ℝ), ∃ n e, ∃ M > (0 : ℕ), ∀ᶠ i in l,
  ∃ Z, Dom (X.self.all.rich (H i)) (w • h i) Z ∧ Nonempty (Polar X n e w (h i) (M • f i) Z)

variable {X}

end FormsAsCovers.Summit.Transport
