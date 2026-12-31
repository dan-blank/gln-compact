import AnabelianGeometry.Foundations.Valuations.AdaptedBasis.Approximation
import AnabelianGeometry.Foundations.Valuations.TraceAtPlace.DiscreteValuationRings
import AnabelianGeometry.Foundations.Adeles.LevelNorm.Residues

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem valuation_pow_mul_unit_add_eq {L : Type} [Field L] (B : ValuationSubring L) {p u r : L} (j : ℕ)
    (hp0 : p ≠ 0) (hp : B.valuation p < 1) (hu : B.valuation u = 1)
    (hr : B.valuation r ≤ B.valuation p ^ (j + 1)) :
    B.valuation (p ^ j * u + r) = B.valuation p ^ j := by
  have hv0 : B.valuation p ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
  have h1 : B.valuation (p ^ j * u) = B.valuation p ^ j := by rw [map_mul, map_pow, hu, mul_one]
  have h2 : B.valuation r < B.valuation (p ^ j * u) := by
    rw [h1]
    calc B.valuation r ≤ B.valuation p ^ (j + 1) := hr
      _ = B.valuation p ^ j * B.valuation p := pow_succ _ _
      _ < B.valuation p ^ j * 1 :=
          mul_lt_mul_of_pos_left hp (pow_pos (zero_lt_iff.2 hv0) _)
      _ = B.valuation p ^ j := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ h2, h1]
