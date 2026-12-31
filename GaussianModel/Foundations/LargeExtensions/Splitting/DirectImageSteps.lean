import GaussianModel.Foundations.LargeExtensions.Splitting.CocycleSummands
import GaussianModel.Foundations.LargeExtensions.Splitting.CauchySequences

namespace GaussianFoundations.Splitting.Leg
open Lin.Sub Galois Roots Topology
open Filter hiding map comap
variable {L Ω : Lin} [World L] [Tensor Ω] {ι G : Type} [Finite ι] [Group G] [TopologicalSpace G] {ε : ℝ}

theorem eventually_near (ρ : Action G Ω) (e : 0 < ε) (Z : Ω.Sub ι) : ∀ᶠ g in 𝓝 1, dist (ρ g Z) Z ≤ ε :=
  (((ρ.continuous Z).dist (continuous_const (y := Z))).tendsto' 1 0 (by simp)).eventually_le_const e

variable [Complete Ω] [MeasurableSpace G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]
  {σ : Setting L Ω G} (a : Leg σ) {t : Tilt (Ω.Sub ι)} (o : t.All (On a.Tᶜ).Mem) (D : ι → L.Div) (s : ℝ)
include o

end GaussianFoundations.Splitting.Leg
