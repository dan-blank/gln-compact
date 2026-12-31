import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open Matrix Module
open MvPowerSeries (X C)
open ProPGrothendieck.NumberFieldCase₂ (pp)
section
variable (p : ℕ) [Fact p.Prime] (n : ℕ)
abbrev MvPowerSeriesOverPadicSeries : Type := MvPowerSeries (Fin n) (PowerSeries ℚ_[p])
abbrev MM : Type := FractionRing (MvPowerSeriesOverPadicSeries p n)
abbrev DerivationFamily₂ : Type := (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] Derivation ℚ_[p] (MM p n) (MM p n)
variable {p n} {r : ℕ} (a : Fin r → Fin n → ℚ_[p]) (v b : Fin n → ℚ_[p]) (W : Submodule ℚ_[p] (Fin n → ℚ_[p])) (D : DerivationFamily₂ p n)
variable {I Y : Type} [Fintype Y] [DecidableEq Y] (pl : Y → I) (d : Y → MvPowerSeriesOverPadicSeries p n) (Z : Set (Y → MvPowerSeriesOverPadicSeries p n))
end
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
