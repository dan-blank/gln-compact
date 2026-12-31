import ArtinConjecture.GaloisFields.LFunctions.GammaFactors.StripHolomorphy
import ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
open Complex MeasureTheory

namespace ArtinGaloisProofs.GammaFactorHolomorphy₂
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem q_two (x : LocalCorrespondence.LF) : 2 ≤ x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem norm_cpow_mul_I_and_neg_eq_one {q : ℝ} (hq : 0 < q) (y : ℝ) : ‖(q : ℂ) ^ (y * I)‖ = 1 ∧ ‖(q : ℂ) ^ (-(y * I))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.norm_cpow_eq_rpow_re_of_pos hq]
  simp

theorem good_of_form {A : ℝ} {m : ℕ} {M : Fin m → Multiset ℂ} {c : Fin m → ℂ} {P : ℂ → ℂ}
    (hP : ∀ X, P X = ∏ b, ((M b).map fun α => 1 - α * c b * X).prod) (hc : ∀ b, ‖c b‖ = 1)
    (hM : ∀ b, ∀ α ∈ M b, ‖α‖ ≤ A) : ∃ d, Good A d P :=
  ⟨_, good_congr (good_roots M c fun b α hα => by rw [norm_mul, hc b, mul_one]; exact hM b α hα) rfl
    (fun X => (hP X).symm)⟩

theorem unit_smul {N : ℕ} (z : Circle) (g : Matrix.unitaryGroup (Fin N) ℂ) :
    star ((z : ℂ) • g.val) * ((z : ℂ) • g.val) = 1 := by
  rw [star_smul, smul_mul_smul_comm, Matrix.UnitaryGroup.star_mul_self]
  have : star (z : ℂ) * (z : ℂ) = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Circle.norm_coe]; simp
  rw [this, one_smul]

theorem unit_one {N : ℕ} (g : Matrix.unitaryGroup (Fin N) ℂ) : star g.val * g.val = 1 :=
  Matrix.UnitaryGroup.star_mul_self g

end ArtinGaloisProofs.GammaFactorHolomorphy₂
