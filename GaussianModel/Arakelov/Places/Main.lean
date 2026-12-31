import GaussianModel.Arakelov.Places.AperiodicPlaces
import GaussianModel.Arakelov.Places.FinitePlaces

namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Places Filter Topology MeasureTheory GaussianVarieties GaussianVarieties.Pascal Setting Ground
open RankTwoForms.Planes (Width Frame)
variable [Ground] {α ι κ : Type} [Finite ι] [Finite κ] {b ε h : ℝ}

theorem ae_infinite : ∀ᵐ v : L.Place, 0 < order matrices.infty v → ∀ t > 0, ∃ z, modulus z = t ∧ Fixes z v := by
  filter_upwards [ae_periods, ae_over] with v h o p t pos
  simpa only [Real.exp_log pos] using exists_fixes (t := Real.log t) ((h.1 none ((o none).2 p)).ge trivial)

theorem ae_scales (s) : ∀ᵐ v : L.Place, 0 < order (spot s) v → ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, Kbar X →
    ∀ z, Fixes z v → ∀ a, tailOf f (act z X) v (modulus z * a) = tailOf f X v a := by
  filter_upwards [ae_periods, ae_over, ae_measures s] with v h o m pos _ _ _ _ f _ x _ using (m ((o s).2 pos)).scales (h.1 s ((o s).2 pos)) f x

end Arakelov.Places
