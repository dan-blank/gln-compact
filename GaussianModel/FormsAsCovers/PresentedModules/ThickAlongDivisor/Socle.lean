import GaussianModel.FormsAsCovers.SheafTests.Complexes.Main
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.IntersectionNumbers
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Rounding

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language.True
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter FormsAsCovers.Tests Grand Grand.GradedComplexes HomologicalComplex
open FormsAsCovers.Tests.Cox (ob)

variable {G B S P R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r n : ℕ} (𝔸 : Axes 𝒜 r)
  [Ring R] [BigLength R] (M : GrMod 𝒜 (ModuleCat.{0} R))

variable {𝔸 M}

theorem hl_toReal_le_norm_twist (E : 𝔸.Mod R) (a j) : (E.obj.hl a j).toReal ≤ ‖(Mods.tw a).obj E‖ := by
  refine ENNReal.toReal_mono ((Mods.tw a).obj E).2.ne ?_
  rw [esize_eq_esum_first]
  refine le_trans (le_trans ?_ (ENNReal.le_tsum j)) tsum_le_finiteSupportSum
  exact le_trans (by simp [cohomologyLength_twist₂]) (Finset.single_le_sum (f := fun n : ℕ => ((𝔸.twist R a).obj E.obj).hl (n • 𝔸.h) j) (by simp) (Finset.mem_range.2 r.succ_pos))

variable [Module ℝ G] [NeZero r] [Algebra ℚ R] (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n) {D k a : G}

end FormsAsCovers.Language.True
