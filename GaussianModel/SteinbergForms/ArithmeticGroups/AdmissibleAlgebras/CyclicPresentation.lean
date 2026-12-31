import GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.CyclicAlgebras
import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.Frobenius
import GaussianModel.SteinbergForms.Adic.Prime
import GaussianModel.SteinbergForms.Statement.Forms

noncomputable section
namespace SteinbergForms.Hasse
open NumberField TensorProduct Module
open GaussianFoundations.Ideles hiding ord

section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] {n : ℕ} {v : Place F}

variable [IsCMField F]

variable (F) in
def bar : Gal(F/ℚ) := (IsCMField.complexConj F).restrictScalars ℚ

@[simp] theorem bar_mul_bar : bar F * bar F = 1 := AlgEquiv.ext (IsCMField.complexConj_apply_apply F)

@[simp] theorem bar_bar : bar F • bar F • v = v := by simp [smul_smul]

end

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] {a : F}

end SteinbergForms.Hasse
