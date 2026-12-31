import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.VanishingPolynomial

noncomputable section

namespace PadicSections
namespace G
namespace PsiOnPolynomials

open Polynomial

theorem si_algebraMap_eq_algebraMap_expand {R : Type} [CommRing R] {Y : Finset R} {q : ℕ} (D : PsiSemilinearData.Dat (StableImageTrace.A0 R Y) q)
    (hsi : D.si (StableImageTrace.yA R Y) = StableImageTrace.yA R Y ^ q)
    (hC : ∀ r : R, D.si (algebraMap R[X] (StableImageTrace.A0 R Y) (C r)) = algebraMap R[X] (StableImageTrace.A0 R Y) (C r))
    (W : R[X]) :
    D.si (algebraMap R[X] (StableImageTrace.A0 R Y) W) = algebraMap R[X] (StableImageTrace.A0 R Y) (expand R q W) := by
  have h : D.si.comp (algebraMap R[X] (StableImageTrace.A0 R Y)) =
      (algebraMap R[X] (StableImageTrace.A0 R Y)).comp (expand R q).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [hC]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_X, map_pow]
      exact hsi
  exact RingHom.congr_fun h W

theorem psi_poly {R : Type} [CommRing R] {Y : Finset R} {q : ℕ} [NeZero q]
    (D : PsiSemilinearData.Dat (StableImageTrace.A0 R Y) q)
    (hsi : D.si (StableImageTrace.yA R Y) = StableImageTrace.yA R Y ^ q)
    (hC : ∀ r : R, D.si (algebraMap R[X] (StableImageTrace.A0 R Y) (C r)) = algebraMap R[X] (StableImageTrace.A0 R Y) (C r))
    (hy : D.y = StableImageTrace.yA R Y) (W : R[X]) :
    PsiSemilinearData.psi D (algebraMap R[X] (StableImageTrace.A0 R Y) W) = algebraMap R[X] (StableImageTrace.A0 R Y) (contract q W) := by
  unfold PsiSemilinearData.psi
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h : algebraMap R[X] (StableImageTrace.A0 R Y) W = (Equiv.ofBijective _ D.dec)
      (fun r : Fin q => algebraMap R[X] (StableImageTrace.A0 R Y) (contract q (divX^[r] W))) := by
    rw [Equiv.ofBijective_apply]
    simp only [si_algebraMap_eq_algebraMap_expand D hsi hC, hy]
    conv_lhs => rw [VanishingPolynomial.decomp q hq W]
    rw [map_sum, Fin.sum_univ_eq_sum_range
      (fun r => algebraMap R[X] (StableImageTrace.A0 R Y) (expand R q (contract q (divX^[r] W))) *
        StableImageTrace.yA R Y ^ r) q]
    simp only [map_mul, map_pow]
  rw [h, Equiv.symm_apply_apply]
  simp

end PsiOnPolynomials
end G
end PadicSections
