import GaussianModel.RankTwo.Statement
import GaussianModel.Foundations.Ideles.Adeles

noncomputable section
namespace Automorphic.Forms
open NumberField RankTwoForms.Statement GaussianFoundations.Ideles Matrix.GeneralLinearGroup
variable {F L : Type} [Field F] [NumberField F] [NormedField L]

def Within (r : ℝ) (M : Matrix (Fin 2) (Fin 2) L) : Prop := ∀ i j, ‖M i j‖ ≤ r

def Near (r : ℝ) (k : GL (Fin 2) L) : Prop := Within r (k.1 - 1) ∧ Within r (k⁻¹.1 - 1)

variable [IsUltrametricDist L] {r s : ℝ}

theorem Within.mul {M N : Matrix (Fin 2) (Fin 2) L} (a : Within r M) (b : Within s N) : Within (r * s) (M * N) := fun i j =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun k _ => norm_mul_le_of_le (a i k) (b k j)

theorem Near.conj {g k : GL (Fin 2) L} (h : Near r k) (a : Within s g.1) (b : Within s g⁻¹.1) : Near (s * r * s) (g⁻¹ * k * g) :=
  ⟨by simpa [-Matrix.coe_units_inv, mul_sub, sub_mul] using (b.mul h.1).mul a,
    by simpa [-Matrix.coe_units_inv, mul_sub, sub_mul, mul_assoc] using (b.mul h.2).mul a⟩

def point (f : Eigenform F) : GL (Fin 2) (Adele F) := (Function.ne_iff.1 f.ne_zero).choose

theorem point_ne (f : Eigenform F) : f.φ (point f) ≠ 0 := (Function.ne_iff.1 f.ne_zero).choose_spec

end Automorphic.Forms
