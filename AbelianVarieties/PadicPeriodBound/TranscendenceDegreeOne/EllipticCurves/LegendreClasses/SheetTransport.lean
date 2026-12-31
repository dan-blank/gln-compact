import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.GaloisRepresentations.DeckOrbit.DeckInGalois
import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.GaloisFromTowers
import AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
section
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {F : Type} [Field F] {s t u : Fn n → F}
variable [hl : Fact l.Prime]
instance instNeZeroNatHPow_abelianVarieties (ν : ℕ) : NeZero (l ^ ν) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
end

theorem fam₃ : Φ₃.Fam 3 := sigma_fibre _ 3 (by norm_num) (by decide) (thetaFamily_raw_moving (by norm_num))
theorem finiteDimensional_gaussianRationals : FiniteDimensional ℚ BaseSubfield₂ := IntermediateField.adjoin.finiteDimensional (IsIntegral.of_pow (n := 4) (by norm_num) (by rw [I_pow_four]; exact isIntegral_one))
theorem std₃ : Std Φ₃ BaseSubfield₂ 3 := ⟨fam₃, le_rfl, finiteDimensional_gaussianRationals⟩
instance : Φ₃.InvertsTwo := std₃.invertsTwo
variable {N : ℕ} (X : Tow Φ₃ BaseSubfield₂ N) {F : Type} [Field F] {τ τ' : Pt}
variable {p : ℕ} [hp : Fact p.Prime] {j : ℂ →+* ℂ_[p]}
end MumfordTateTateForms.LG.Sd
