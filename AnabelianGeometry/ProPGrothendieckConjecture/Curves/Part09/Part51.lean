import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part52
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part53
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open Polynomial in
theorem pt_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {R M : Subring F}
    (cM : ∀ c : Qb p, algebraMap _ F c ∈ M) (le : M ≤ R) (φ : R →+* ℂ_[p]) (φc : ∀ c, φ ⟨_, le (cM c)⟩ = c) (h : ∀ y : R, y.1 ∈ M → v y < 1 → ‖φ y‖ < 1) (S : Finset R) (l : ∀ y ∈ S, v y < 1)
    (i : ∀ c, (∏ y ∈ S, (⟨_, le (cM c)⟩ - y)).1 ∈ M) {y : R} (m : y ∈ S) : ‖φ y‖ < 1 := by
  have : ‖φ y‖ < 1 ∨ 1 ≤ ‖∏ b ∈ S, (φ y - φ b)‖ := (UniformSpace.Completion.denseRange_coe (α := Qb p)).induction_on (p := fun w => ‖w‖ < 1 ∨ 1 ≤ ‖∏ b ∈ S, (w - φ b)‖) (φ y)
    (IsClosed.union (s₁ := {w : ℂ_[p] | ‖w‖ < 1}) (by simpa [Metric.ball] using IsUltrametricDist.isClosed_ball (0 : ℂ_[p]) 1) (isClosed_le continuous_const (continuous_finsetProd _ fun _ _ => continuous_id.sub continuous_const).norm)) fun c => (lt_or_ge _ _).imp_right fun o => by
      rw [PadicComplex.norm_extends] at o
      have c0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans_le o)
      have c1 := (norm_inv c).trans_le (inv_le_one_of_one_le₀ o)
      have k := h (⟨_, le (cM c⁻¹)⟩ ^ S.card * ∏ y ∈ S, (⟨_, le (cM c)⟩ - y) - 1) (sub_mem (mul_mem (pow_mem (cM _) _) (i c)) (one_mem _)) (by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_induction _ (fun y : R => v (y - 1 : R) < 1) (fun a b a1 b1 => ?_) (by simp) fun y m => ?_
        · rw [show a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) by ring]
          exact abv_add_lt_of_lt_of_lt na ((v.map_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) a1 b1.le)) (abv_add_lt_of_lt_of_lt na a1 b1)
        · change v (algebraMap _ F c⁻¹ * (algebraMap _ F c - y) - 1) < 1
          rw [mul_sub, ← map_mul, inv_mul_cancel₀ c0, map_one, sub_sub_cancel_left, v.map_neg, map_mul, vc]
          exact mul_lt_one_of_nonneg_of_lt_one_right c1 (v.nonneg _) (l y m))
      simp only [map_sub, map_mul, map_pow, map_prod, map_one, φc] at k
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (k.trans_eq (norm_one (α := ℂ_[p])).symm).ne
      rw [sub_add_cancel, norm_one, max_eq_right k.le, norm_mul, norm_pow, PadicComplex.norm_extends] at this
      exact this.ge.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) c1))
  refine this.resolve_right ?_
  rw [Finset.prod_eq_zero (f := fun b => φ y - φ b) m (sub_self _)]
  simp
end ProPGrothendieck.CurveTowers.O
