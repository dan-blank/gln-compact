import GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.ClassNumberOne
import GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.HaarMeasure

noncomputable section
namespace Automorphic.Example
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement
open MeasureTheory hiding integral
open GaussianFoundations.Ideles hiding real level continuous_real
open scoped AdeleRing MatrixGroups UpperHalfPlane
variable {f : ℍ → ℂ} {g u : GL (Fin 2) 𝔸[ℚ]} {x : 𝔸[ℚ]}

theorem upper_reduced (h : x ∈ integral ℚ) : upperRightHom x ∈ reduced := reduced_of_det (by simp [mem_whole, h]) (by simp) (by simp)

def atInfinity (t : ℝ) : 𝔸[ℚ] := withArch (algebraMap ℝ _ t) 0

@[simp] theorem real_withArch (t : ℝ) (x) : real (withArch (algebraMap ℝ _ t) x) = t := by simp only [real, RingHom.comp_apply, arch_withArch]; rfl

theorem atInfinity_mem (t) : atInfinity t ∈ integral ℚ := fun v => by rw [atInfinity, ev_withArch]; simp

variable (modular : ∀ (s : SL(2, ℤ)) z, f (s • z) = f z)
include modular

end Automorphic.Example
