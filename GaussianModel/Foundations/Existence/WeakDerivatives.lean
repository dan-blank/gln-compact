import GaussianModel.Foundations.Existence.FlatBundles

namespace GaussianFoundations.Existence
open MeasureTheory

class Gleason (G : Type) extends Group G, MetricSpace G, MeasurableSpace G, IsTopologicalGroup G, CompactSpace G, BorelSpace G where
  [left : IsIsometricSMul G G]
  [right : IsIsometricSMul Gᵐᵒᵖ G]
  escape : ∃ C, ∀ g : G, g ≠ 1 → ∃ j : ℕ, j * dist g 1 ≤ C ∧ 1 < dist (g ^ j) 1

attribute [instance] Gleason.left Gleason.right

end GaussianFoundations.Existence
