import GaussianModel.MaassForms.AdicConstants.OneNumberField.FiniteStage
import GaussianModel.Foundations.Cube.Main
import GaussianModel.MaassForms.AdicConstants.OneNumberField.AdditionalOperators
import GaussianModel.MaassForms.AdicConstants.OneNumberField.SecondConditioning
import GaussianModel.Foundations.Motives.Readings.Main

noncomputable section
namespace Maass.First
open GaussianFoundations GaussianFoundations.TestsBoundedBy Equiv
open GaussianFoundations.Motives.Split (End Size)
variable {K : Type} [Field K] [NumberField K] {L : Lin}

def Kernels.matrices [Sited L] (ρ : Kernels K (End L)) (o : ∀ {I k}, Good I k → On I (ρ.act k).graph)
    (e : ∀ {I k} (s t), Good I k → perm (swap s t) (ρ.act k).graph = (ρ.act fun n => (k n).move (swap s t)).graph) : Matrices .factorial K Adic.Admissible L where
  act := ρ.act
  act_unit := (congrArg _ (kernel_unit (σ := .factorial))).trans ρ.act_one
  act_congr R _ _ a b h := ρ.act_congr (.kernel R a) (.kernel R b) (h.mono fun n e => by ext; simp only [Chart.kernel, e])
  act_add R _ _ := ρ.add_kernel R
  act_mul R _ _ := ρ.mul_kernel R
  act_tens R R' d a b x y := (congrArg _ (kernel_tens R R' a d b)).trans (ρ.mul (.kernel R x) (.kernel R' y)).symm
  perm_act R g a x := by
    have x := Good.kernel R x
    obtain ⟨h, p, k⟩ := exists_swaps g (fun h => perm h (ρ.act (R.kernel a)).graph = (ρ.act fun n => Ker.move h (R.kernel a n)).graph) (perm_one _)
      (fun s t h _ _ p => by rw [perm_mul, p, e s t (x.move h)]; rfl) R.sites
    have k s m := k s (.inl m)
    rw [← On.congr (o x) k, p, kernel_move]; simp only [(x.loc _).move_congr k]

end Maass.First
