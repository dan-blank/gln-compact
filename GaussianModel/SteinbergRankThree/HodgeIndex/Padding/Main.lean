import GaussianModel.SteinbergRankThree.HodgeIndex.Padding.RoofExistence
import GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.MapsFromRoofs
import GaussianModel.SteinbergRankThree.HodgeIndex.Volume.BogomolovHulls

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ε : ℝ}

namespace Pads
variable {𝓕 : Family V} {N R : ℕ → Sys Ω} {a γ η : ℝ}

theorem eventually_term_le (n : 𝓕.Rational N) (v : 𝓕.vol N = 1) (r : 𝓕.Rational R) (a0 : 0 < a) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (w : 0 < η)
    (full : a ^ 2 ≤ 𝓕.hull R (a ^ 2)) (le : 𝓕.inter N R + η < a * (1 + γ ^ 2)) (h : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·), Good 𝓕 N (fun n => (p n).1) η) :
    ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), 𝓕.term R (2 * a ^ 2) (n, p) ≤ (1 + 5 * γ) * a ^ 2 := eventually_of_pads <| by
  filter_upwards [h, r.hullIn_le_sqrt w, 𝓕.pads_over fun n => mul_pos w (𝓕.unit_pos n)] with p g own ⟨o, z⟩
  have x := g.rational.mul r
  have l : 0 < (a * (1 + γ)) ^ 2 := by positivity
  obtain ⟨K, σ, s, big, few⟩ := exists_hasShare_hullIn_le x z own l (by positivity : 0 ≤ 2 * a ^ 2)
  have small : σ < γ := by
    obtain rfl | pos := s.nonneg.eq_or_lt
    · exact γ0
    have := (within s).stable n v x (full.trans (mul_comm R _ ▸ hull_le_mul r.over o (sq_nonneg a)))
    rw [inter_mul n g.rational r] at this
    exact lt_of_mul_lt_mul_right (by linear_combination this + le + g.degree + σ * le_inter n v (s.rational x pos) (big pos)) (mul_pos a0 γ0).le
  exact (tendsto_hullIn x.over z (by positivity)).eventually_le_const (by linear_combination few + a ^ 2 * (2 * small + γ * γ1))

end Pads

end SteinbergRankThree.Hodge
