import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.FiniteDepth.Defs
import GaussianModel.RankTwo.Foundations.ValuedFields.Generators

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {L : Lin} [Tensor L] [ValuedField L] {κ μ : Type} [Finite κ] [Finite μ] {a b : ℝ} (X Y X' Y' : L.Sub κ)

@[simp] theorem boundedElementaryDivisorRank_zero : boundedElementaryDivisorRank 0 X Y = exc (red X) (red Y) := by simp [boundedElementaryDivisorRank, exc, fib_sup]

theorem boundedElementaryDivisorRank_le_add (a) : boundedElementaryDivisorRank a X Y ≤ boundedElementaryDivisorRank a X' Y' + dist X X' + 2 * dist Y Y' := by
  have k {A B : L.Sub κ} {Z} (l : lat B ≤ Z) : gens (lat A) Z ≤ dist A B :=
    (gens_anti _ l).trans (by simpa [gens_lat, lat_inf_sub, excess_eq_rank_sub_rank_inf₂, inf_comm] using excess_le_dist₂ A B)
  have h := (excess_lead_le_gens a (lat X ⊔ lat Y) (lat X' ⊔ lat Y')).trans (gens_sup_le ..)
  grw [k (A := X) (B := X') (le_sup_of_le_right le_sup_left), k (A := Y) (B := Y') le_sup_right] at h
  unfold boundedElementaryDivisorRank
  linarith [rk_le_rk_add_excess (lead a (lat X ⊔ lat Y)) (lead a (lat X' ⊔ lat Y')), (abs_le.1 (abs_rk_sub_le Y Y')).1]

@[fun_prop] theorem continuous_boundedElementaryDivisorRank {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub κ} (x : Continuous X) (y : Continuous Y) :
    Continuous fun t => boundedElementaryDivisorRank a (X t) (Y t) := by
  have h := LipschitzWith.of_le_add_mul' (f := fun p : L.Sub κ × L.Sub κ => boundedElementaryDivisorRank a p.1 p.2) 3 fun p q => by
    rw [Prod.dist_eq]
    linarith [boundedElementaryDivisorRank_le_add p.1 p.2 q.1 q.2 a, le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]
  simpa only [Function.comp_def] using h.continuous.comp (x.prodMk y)

end SteinbergRankThree.Separation
