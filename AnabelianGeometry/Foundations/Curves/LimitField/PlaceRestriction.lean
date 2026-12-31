import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.CountableModels.ZerosAndPoles
import AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel
namespace PlacesAlgebraicExtension

open B

variable {K L N : Type} [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N] [Algebra L N]
  [IsScalarTower K L N]

omit [Algebra K L] [Algebra K N] [IsScalarTower K L N] in
theorem comap_ne_top (hal : Algebra.IsAlgebraic L N) (V : ValuationSubring N) (hV : V ≠ ⊤) :
    V.comap (algebraMap L N) ≠ ⊤ := by
  intro h
  apply hV
  rw [eq_top_iff]
  intro x _
  obtain ⟨p, hp0, hpx⟩ := hal.isAlgebraic x
  let q : Polynomial L := p * Polynomial.C (p.leadingCoeff)⁻¹
  have hq : q.Monic := Polynomial.monic_mul_leadingCoeff_inv hp0
  refine FiniteZerosPoles.mem_of_root V (q.map (algebraMap L N)) (hq.map _) (fun n => ?_) ?_
  · rw [Polynomial.coeff_map]
    have : q.coeff n ∈ V.comap (algebraMap L N) := by rw [h]; exact ValuationSubring.mem_top _
    exact this
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, hpx, zero_mul]

end PlacesAlgebraicExtension
end MarkedCurveModel
end G
end PadicSections
