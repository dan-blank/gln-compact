import ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.FixedFields
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.CircleCohomologyDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cong_refl (z : Fl p) (c : ℕ) (x : Circ p) : Cong z c x x := by
  intro n; simp

theorem cong_symm {z : Fl p} {c : ℕ} {x y : Circ p} (h : Cong z c x y) : Cong z c y x := by
  intro n; have := h n; rw [← dvd_neg] at this; simpa using this

theorem cong_trans {z : Fl p} {c : ℕ} {x y w : Circ p} (h : Cong z c x y) (h' : Cong z c y w) :
    Cong z c x w := by
  intro n; have := dvd_add (h n) (h' n); simpa using this

theorem cong_add {z : Fl p} {c : ℕ} {x y x' y' : Circ p} (h : Cong z c x y) (h' : Cong z c x' y') :
    Cong z c (x + x') (y + y') := by
  intro n; have := dvd_add (h n) (h' n)
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply] at this ⊢
  convert this using 1; ring

theorem cong_mulX_zero_of_le (z : Fl p) {a c : ℕ} (h : c ≤ a) (x : Circ p) : Cong z c (circleMulXPow z a x) 0 := by
  intro n; rw [sub_zero, circleMulXPow_apply]; exact ((pow_dvd_pow _ h).trans (dvd_mul_right _ _))

theorem mulX_add (z : Fl p) (k : ℕ) (x y : Circ p) : circleMulXPow z k (x + y) = circleMulXPow z k x + circleMulXPow z k y := by
  ext n; simp only [circleMulXPow_apply, Finsupp.coe_add, Pi.add_apply]; ring

theorem mulX_mulX (z : Fl p) (a b : ℕ) (x : Circ p) : circleMulXPow z a (circleMulXPow z b x) = circleMulXPow z (a + b) x := by
  ext n; simp only [circleMulXPow_apply]; push_cast; rw [pow_add, show n - a - b = n - (a + b) by ring]; ring

theorem galoisMapCirc_add (z : Fl p) (g : Γ p) (x y : Circ p) : untwistedCircleAction z g (x + y) = untwistedCircleAction z g x + untwistedCircleAction z g y := by
  ext n; simp only [untwistedCircleAction_apply, Finsupp.coe_add, Pi.add_apply, map_add]; ring

theorem act_add (z : Fl p) (c : ℕ) (g : Γ p) (x y : Circ p) : act z c g (x + y) = act z c g x + act z c g y := by
  unfold ArtinGalois.FrobeniusAnnulusCircle.act
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [galoisMapCirc_add, mulX_add, smul_add]

theorem cong_mulX {z : Fl p} {c : ℕ} (a : ℕ) {x y : Circ p} (h : Cong z c x y) :
    Cong z c (circleMulXPow z a x) (circleMulXPow z a y) := by
  intro n; have := h (n - a)
  simp only [Finsupp.coe_sub, Pi.sub_apply, circleMulXPow_apply] at this ⊢
  rw [← mul_sub]; exact this.mul_left _


end
end ArtinGaloisProofs.CircleCohomologyDescent
