import GaussianModel.MaassForms.Automorphic.NewformExistence.HeckeCommutativity
import GaussianModel.MaassForms.Automorphic.AdelicLift.Newform

noncomputable section
namespace Maass.Automorphic.Exists
open Adelic Lift Statement Finset UpperHalfPlane MeasureTheory
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {v : H ℓ} {f : ℍ → ℝ} {F : Edges ℓ → ℝ}

variable (ℓ) in
theorem one : ¬ℓ ∣ 1 := Nat.Prime.not_dvd_one Fact.out

variable (ℓ) in
def fricke : SL(2, ℝ) := ModularGroup.S * stretch ℓ true

theorem coe_fricke (z : ℍ) : ((fricke ℓ • z : ℍ) : ℂ) = -1 / (ℓ * z) := by
  rw [fricke, mul_smul]
  refine (congrArg _ (modular_S_smul _)).trans ?_
  simp [coe_stretch]; ring

@[simp] theorem fricke_fricke (z : ℍ) : fricke ℓ • fricke ℓ • z = z := by
  have := NeZero.ne (ℓ : ℂ)
  ext; simp only [coe_fricke]; field_simp

end Maass.Automorphic.Exists
