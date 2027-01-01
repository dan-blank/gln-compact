import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix MvPolynomial

section
variable {A : Type} [CommRing A] {g : ℕ}

theorem sz_mu_add_left (y z w : Fin g ⊕ Fin g → A) : mu (y + z) w = mu y w + mu z w := by
  unfold mu; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; ring

theorem sz_mu_add_right (y z w : Fin g ⊕ Fin g → A) : mu w (y + z) = mu w y + mu w z := by
  unfold mu; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; ring

theorem sz_mu_smul_left (c : A) (y w : Fin g ⊕ Fin g → A) : mu (c • y) w = c * mu y w := by
  unfold mu; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem sz_mu_smul_right (c : A) (y w : Fin g ⊕ Fin g → A) : mu w (c • y) = c * mu w y := by
  unfold mu; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem sz_mu_neg_right (y w : Fin g ⊕ Fin g → A) : mu w (-y) = - mu w y := by
  rw [← neg_one_smul A y, sz_mu_smul_right]; ring

theorem sz_mu_sub_right (y z w : Fin g ⊕ Fin g → A) : mu w (y - z) = mu w y - mu w z := by
  rw [sub_eq_add_neg, sz_mu_add_right, sz_mu_neg_right]; ring

theorem sz_mu_comm (y z : Fin g ⊕ Fin g → A) : mu y z = - mu z y := by
  unfold mu; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring

end

end ProPGrothendieck.SurfaceGroupOuterActions.A
