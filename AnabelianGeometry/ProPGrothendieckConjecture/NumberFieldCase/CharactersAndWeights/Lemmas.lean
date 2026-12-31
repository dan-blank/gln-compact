import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Reciprocity
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.TotallyComplexGaloisField
import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Part15
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.PadicLogarithm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part02

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open NumberField ProPGrothendieck.MeasureValuedCocycles Filter
variable {p : ℕ} [Fact p.Prime]
theorem toZModPow_eq_one_iff_dvd_sub_one (k : ℕ) (x : ℤ_[p]) : PadicInt.toZModPow k x = 1 ↔ (p : ℤ_[p]) ^ k ∣ x - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
theorem ru_eq_one_iff_and_mem_Ls_iff (r : ℕ) (u : ℤ_[p]ˣ) : (ru p r u = 1 ↔ (p : ℤ_[p]) ^ (r + 1) ∣ u - 1) ∧ (ru p r u ∈ UnitsReductionKernel p r ↔ (p : ℤ_[p]) ^ r ∣ u - 1) :=
  ⟨Units.ext_iff.trans (toZModPow_eq_one_iff_dvd_sub_one _ _), Units.ext_iff.trans (by rw [← toZModPow_eq_one_iff_dvd_sub_one, ← PadicInt.cast_toZModPow r (r + 1) r.le_succ]; rfl)⟩
end ProPGrothendieck.NumberFieldCase₂
