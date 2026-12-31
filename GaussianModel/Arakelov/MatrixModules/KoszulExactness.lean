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

variable {C} in
abbrev Axes.graded (x : C.Axes r) : C.graded.Axes r :=
  ⟨x.cone, x.unit, x.unit_mem, fun j => const (x.val j), fun j => const_mem (x.mem j), fun _ => commute_const _⟩

variable {C} {y : σ → τ → A} {d : Finset σ → G}

theorem Axes.maps (x : C.Axes r) (a) (U : Finset _) (j) (h : j ∈ U) : C.deg (x.graded.from a U - x.graded.from a (U.erase j)) (x.val j) := by
  simpa [Graded.Axes.from, ← card_erase_add_one h, -card_erase_of_mem, add_smul] using x.mem j

end Arakelov.Forms
