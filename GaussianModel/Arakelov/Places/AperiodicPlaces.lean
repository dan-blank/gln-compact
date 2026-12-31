import GaussianModel.Arakelov.Places.NormDescent
import GaussianModel.Arakelov.Places.Rigidity
import GaussianModel.Arakelov.Places.GenericPlaces

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology GaussianVarieties GaussianVarieties.Pascal Function RankTwoForms.Planes Real Setting Ground
open Maass (ulim HasLim FieldUltrapower)
variable [Ground] {α : Type} [Finite α] {ε b : ℝ} {v : L.Place}

instance instHasLimRealUnitToFunValLineMatrices (f : ℝ → ℝ) (m) : HasLim fun t => val v (line matrices (f t) m) :=
  .of_on ((levels matrices).frame 1).finite.countable fun _ => on_val v (On.mono (on_step ..) (by simp [Levels.sites_frame]))

end Arakelov.Places
