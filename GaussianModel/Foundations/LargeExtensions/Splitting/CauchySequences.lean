import GaussianModel.Foundations.Galois.Label.DirectIntegral

namespace GaussianFoundations.Splitting
open Lin.Sub Galois Topology
open Filter hiding map comap
variable {Ω : Lin} [Tensor Ω] {ι G : Type} [Finite ι] [MeasurableSpace G] {u : Label Ω G} {S T : Set Site} {X Y Z : Ω.Sub ι}
  {l : Filter (Set G)} {δ ε : ℝ}

def Within (u : Label Ω G) (l : Filter (Set G)) (ε : ℝ) (X Y : Ω.Sub ι) : Prop :=
  ∀ᶠ W in l, dist (X ⊓ (u W).pow ι) (Y ⊓ (u W).pow ι) ≤ ε * rk (u W)

theorem Within.symm (h : Within u l ε X Y) : Within u l ε Y X := h.mono fun _ => (dist_comm ..).trans_le
theorem Within.le (h : Within u l δ X Y) (k : δ ≤ ε) : Within u l ε X Y := h.mono fun _ h => h.trans (mul_le_mul_of_nonneg_right k (rk_nonneg _))
theorem Within.trans (h : Within u l δ X Y) (k : Within u l ε Y Z) : Within u l (δ + ε) X Z :=
  (h.and k).mono fun W h => by linarith [h.1, h.2, dist_triangle (X ⊓ (u W).pow ι) (Y ⊓ (u W).pow ι) (Z ⊓ (u W).pow ι)]

variable (o : u.In (On T)) (cS : S.Countable) (cT : T.Countable) (d : Disjoint S T) (x : On (S ∪ T) X)
include o cS cT d x

end GaussianFoundations.Splitting
