import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.OneBranch
import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Axis
import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.MatrixLemmas
import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.Statement
import ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.PrimitiveMeasures
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} {Y : Slice D} (M : MainRep Y)
  {ρ : MatRep D.GK (ZMod p) M.A}

theorem eps_frob {w : Place p} (hd : w.IsDeep D.K) {φ : D.GK} (hφ : w.IsFrob D.K φ) : eps p φ = 1 := hd.2 ⟨hφ.mem_D, φ.2⟩

variable (Y) in
theorem axis₀_injective : Function.Injective Y.axis₀ := Y.axis_injective.comp fun a b h => MvPowerSeries.ext fun n =>
  (ZMod.castHom (dvd_refl p) Y.𝔽).injective (by simpa only [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff n) h)

variable (hY : Y.Laws)
include hY

end ArtinSoluble.R.Nine
