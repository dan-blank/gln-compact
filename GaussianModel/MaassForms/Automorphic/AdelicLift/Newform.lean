import GaussianModel.MaassForms.Automorphic.AdelicLift.Petersson
import GaussianModel.MaassForms.Automorphic.AdelicLift.Cuspidal
import GaussianModel.MaassForms.Automorphic.AdelicLift.SelbergKernel

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic Statement UpperHalfPlane MeasureTheory Filter Topology
open scoped MatrixGroups RealInnerProductSpace
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} {F O : Edges ℓ → ℂ} {odd : Bool} {f g : ℍ → ℂ} {a : ℕ → ℂ}

theorem lap_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : ℍ → E} (h : IsSmooth f) (l : E →L[ℝ] E') :
    IsSmooth (l ∘ f) ∧ lap (l ∘ f) = l ∘ lap f :=
  ⟨fun z => l.contDiff.comp_contDiffAt _ (h z), funext fun z => by
    rw [lap, Function.comp_assoc, ((h z).of_le (by norm_cast)).laplacian_CLM_comp_left]; simp [lap]⟩

variable (n : ¬ℓ ∣ M) 


end Maass.Automorphic.Lift
