import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterContinuity

open B

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem cM_eq (x : k') : HR.cM l a x =
    ((algebraMap (RatFunc k') (HR.MarkedLineTower l a)).comp (algebraMap k' (RatFunc k'))) x := rfl

theorem cM_inj : Function.Injective (HR.cM l a) := by
  intro x y h
  rw [cM_eq, cM_eq] at h
  exact ((algebraMap (RatFunc k') (HR.MarkedLineTower l a)).comp (algebraMap k' (RatFunc k'))).injective h

theorem cM_mul (x y : k') : HR.cM l a (x * y) = HR.cM l a x * HR.cM l a y := by
  rw [cM_eq, cM_eq, cM_eq, map_mul]

theorem cM_pow (x : k') (m : ℕ) : HR.cM l a (x ^ m) = HR.cM l a x ^ m := by
  rw [cM_eq, cM_eq, map_pow]

theorem sig_cM (σ : HR.MarkedLineGaloisGroup l a) (x : k') : σ (HR.cM l a x) = HR.cM l a x := σ.commutes _

theorem tsub_ne (c : k') : HR.tM l a - HR.cM l a c ≠ 0 := by
  intro h
  have h1 : HR.tM l a - HR.cM l a c =
      algebraMap (RatFunc k') (HR.MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') c) := by
    rw [map_sub]; rfl
  rw [h1, map_eq_zero_iff _ (algebraMap (RatFunc k') (HR.MarkedLineTower l a)).injective, sub_eq_zero,
    ← RatFunc.algebraMap_X, IsScalarTower.algebraMap_apply k' (Polynomial k') (RatFunc k') c] at h
  have h2 := RatFunc.algebraMap_injective k' h
  rw [← Polynomial.C_eq_algebraMap] at h2
  exact Polynomial.X_ne_C c h2

theorem root_ne {m : ℕ} (hm : m ≠ 0) (r : HR.MarkedLineTower l a) (c : k')
    (hr : r ^ m = HR.tM l a - HR.cM l a c) : r ≠ 0 := by
  rintro rfl
  rw [zero_pow hm] at hr; exact tsub_ne c hr.symm

theorem act {N : ℕ} [NeZero N] {ζ : k'} (hζ : IsPrimitiveRoot ζ N) (σ : HR.MarkedLineGaloisGroup l a) (c : k')
    (r y : HR.MarkedLineTower l a) (hr : r ^ N = HR.tM l a - HR.cM l a c) (hy : y ^ N = HR.tM l a - HR.cM l a c)
    (v : ℕ) (hσ : σ r = HR.cM l a (ζ ^ v) * r) : σ y = HR.cM l a (ζ ^ v) * y := by
  have hr0 : r ≠ 0 := root_ne (NeZero.ne N) r c hr
  have hz : IsPrimitiveRoot (HR.cM l a ζ) N := hζ.map_of_injective (f := (algebraMap (RatFunc k')
    (HR.MarkedLineTower l a)).comp (algebraMap k' (RatFunc k'))) (cM_inj (l := l) (a := a))
  have h1 : (y * r⁻¹) ^ N = 1 := by
    rw [mul_pow, inv_pow, hy, ← hr, mul_inv_cancel₀ (pow_ne_zero _ hr0)]
  obtain ⟨j, -, hj⟩ := hz.eq_pow_of_pow_eq_one h1
  have hy' : y = HR.cM l a (ζ ^ j) * r := by
    rw [cM_pow, hj, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  rw [hy', map_mul, sig_cM, hσ]; ring

theorem val_eq (y : HR.MarkedLineTower l a) (hy : y ≠ 0) (x z : k') (h1 : HR.cM l a x * y = HR.cM l a z * y) :
    x = z := cM_inj (mul_right_cancel₀ hy h1)

end KummerCharacterContinuity
end G
end PadicSections
