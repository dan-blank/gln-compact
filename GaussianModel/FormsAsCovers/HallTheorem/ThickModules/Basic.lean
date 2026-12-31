import GaussianModel.FormsAsCovers.HallTheorem.ThickModules.Defs
import GaussianModel.AllRanks.Variety.StructureModule
import GaussianModel.AllRanks.Variety.CommonDenominators

namespace FormsAsCovers.Hall

open CategoryTheory GaussianFoundations.Laurent Grand Grand.Variety

variable {K R E V ι : Type} [OpField K] [OpField R] [AddCommGroup E] [Module ℚ E] {X : Pads K E} {j : K →ₒ R} {S : Set GaussianFoundations.Site}
  {deg : V → Val E → ℝ} {D : Val E → ℝ} {u v w : V} {s t : X.Lim} {δ ε η : ℝ}

namespace SecMod

variable (M : SecMod X j S deg) {M' : SecMod X j S deg}

variable {M}

theorem SmallJointImageWith.mono (h : M.SmallJointImageWith v w δ ε) (l : η ≤ δ) : M.SmallJointImageWith v w η ε := fun _ _ f y m k => h f y m (k.trans l)

theorem Generates.mono (h : M.Generates v w δ ε) (l : η ≤ δ) : M.Generates v w η ε := fun σ m k => h σ m (by linarith)

end SecMod

end FormsAsCovers.Hall
