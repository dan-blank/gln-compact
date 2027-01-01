import GaussianModel.Arakelov.MatrixModules.MatrixEntries

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Forms
open Filter Legs RamanujanBound Finset
open Maass (Scale)
variable {τ : Scale} {A G σ : Type} [CommRing A] [AddCommGroup G] [LinearOrder σ] [Fintype σ] {r : ℕ} (C : Forms τ A G)

variable (r) in
protected structure Axes where
  cone : AddSubmonoid G
  unit : G
  unit_mem : unit ∈ cone
  val : Fin (r + 1) → τ → A
  mem (j) : C.deg unit (val j)

variable {C} {y : σ → τ → A} {d : Finset σ → G}

end Arakelov.Forms
