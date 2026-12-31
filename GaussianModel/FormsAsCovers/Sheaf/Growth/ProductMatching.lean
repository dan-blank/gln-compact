import GaussianModel.FormsAsCovers.Sheaf.Growth.RayPowers
import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Growth
import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Main
import GaussianModel.FormsAsCovers.Sheaf.GenericFibre.Defs

noncomputable section
namespace FormsAsCovers.Sheaf.Growth

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology Pigeon
open Submodule (span subset_span span_le)
open UltraPower (diag)
open scoped Pointwise Grand.Volume

section

variable {K F G E β : Type} [OpField K] [OpField F] [OpField G] [Consts K F] [AddCommGroup E] [Module ℚ E] [Fintype β] {S N P W M W' M' : Set F} {Λ δ δ' : ℝ}
  {Y : Pads K E} {D : Val E → ℝ}

theorem exists_both (a b : F) : ∃ y, y ∣ a ∧ y ∣ b ∧ ‖y‖ ≤ ‖a‖ + ‖b‖ := (exists_gcd a b).imp fun _ h => ⟨Dvd.intro _ h.1, Dvd.intro _ h.2.1, h.2.2⟩

end

variable {K k EB EY EX : Type} [OpField K] [OpField k] [Consts K k] [AddCommGroup EB] [Module ℚ EB] [AddCommGroup EY] [Module ℚ EY]
  [AddCommGroup EX] [Module ℚ EX] {dB dY dX : ℕ} {B : Variety K EB dB} {Y : Variety k EY dY} {X : Variety K EX dX} (T : Same.TotalSpaceStructure B Y X) {Λ δ ε : ℝ}

end FormsAsCovers.Sheaf.Growth
