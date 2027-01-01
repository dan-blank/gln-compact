import GaussianModel.FormsAsCovers.ShtukaSquare.Different.ExactFormula
import GaussianModel.FormsAsCovers.ShtukaSquare.Different.Kernels
import GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Geometry

set_option maxHeartbeats 800000

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms Filter Topology Function
open Grand.Variety (ev)
open scoped ENNReal

namespace True.Polarised
variable {K σ : Type} [OpField K] [Fintype σ] [Nonempty σ] {d : ℕ} [NeZero d] (X : Polarised K σ d)

theorem len_eq (t : ℝ) : X.geometry.len (X.geometry.Γ t) = X.tower.len (const σ t) :=
  (congrArg ENNReal.toReal (X.tower.Rk_Γ _)).trans (ENNReal.toReal_ofReal (X.tower.len_nonneg _))

theorem loose [Subsingleton σ] : X.geometry.Loose where
  lim_le {ι _ x y t r t'} pos h := by
    have := X.tower.Rk_along (x := fun _ : Unit => x) (x' := y) (t := fun _ => const σ t) (t' := fun j => const σ (t' j)) pos
    simp only [X.tower.image_unit] at this
    exact this fun ε p => Nat.hyperfilter_le_atTop (h ε p)
  lim_mem {x a} h := X.tower.along_mem (a := const σ a) fun t ε p => by
    obtain ⟨t, rfl⟩ : ∃ s, const σ s = t := ⟨t (Classical.arbitrary σ), funext fun _ => congrArg t (Subsingleton.elim ..)⟩
    by_cases z : Pos (const σ t)
    · exact Nat.hyperfilter_le_atTop (h t (z (Classical.arbitrary σ)) ε p)
    · exact .of_forall fun _ => by rw [Tower.im, X.tower.Γ_eq_bot z, Submodule.map_bot, Rk.bot_left]; exact zero_le

end True.Polarised
end FormsAsCovers.Blur
