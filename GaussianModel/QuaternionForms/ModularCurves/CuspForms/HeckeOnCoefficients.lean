import GaussianModel.QuaternionForms.ModularCurves.CuspForms.Periods

noncomputable section
namespace QuaternionForms.Modular.Forms
open CongruenceSubgroup Filter Function Complex
open UpperHalfPlane hiding I
open scoped Real

variable {N p q : ℕ} {f : ℍ → ℂ} {c : ℕ → ℂ}

def coef (f : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

end QuaternionForms.Modular.Forms
