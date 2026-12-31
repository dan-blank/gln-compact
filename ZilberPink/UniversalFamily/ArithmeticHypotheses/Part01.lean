import ZilberPink.UniversalFamily.Arithmetic.Part02
import ZilberPink.MumfordTateComplexity.DescentStatements

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1.AR
open Matrix Complex SiegelZilberPink NumberField Filter Topology IsDedekindDomain
open Real (posLog)

structure Sq0 where
  𝒰 : Ultrafilter ℕ
  k : ℕ → Fld
  nf : ∀ m, NumberField (k m)
  h : ℕ → ℝ
  pos : ∀ m, 0 < h m
  big : Tendsto (fun m => (@lrd (k m) (nf m) + Module.finrank ℚ (k m)) / h m) 𝒰 (𝓝 0)
abbrev Sq0.G (S : Sq0) := Germ (S.𝒰 : Filter ℕ) ℂ
variable {g : ℕ}
def tz (M : ℕ) (τ : Pt g) (c : LevelCharacteristic g M) (z : Fin g → ℂ) : ℂ := thz τ (fun i => ((c i : ℕ) : ℚ) / M) z
end HypothesesPart1.AR
