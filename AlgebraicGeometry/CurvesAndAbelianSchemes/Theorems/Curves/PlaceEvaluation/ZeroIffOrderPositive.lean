import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.SupersingularNodePlaces
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.MaximalIdeal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.MemIffNonnegative
namespace FermatProofs.S_AlgebraicCurve_Place_evalAt_eq_zero_iff_one_le_ord

open AlgebraicCurve ModularCurve

namespace EvalZeroIffOrdPos
namespace KerX

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem evalAt_eq_zero_iff_one_le_ord (x : Place K F) (hx : x.IsRational) {f : F} (hf0 : f ≠ 0)
    (hf : f ∈ x.toValuationSubring) : x.evalAt f = 0 ↔ 1 ≤ x.ord f := by
  constructor
  · intro h0
    by_contra hlt
    have hnn : 0 ≤ x.ord f := (Place.mem_iff_ord_nonneg x hf0).mp hf
    exact Place.evalAt_ne_zero x hx hf0 (by omega) h0
  · intro h1
    have hmem : (⟨f, hf⟩ : x.toValuationSubring) ∈ IsLocalRing.maximalIdeal x.toValuationSubring :=
      (Place.mk_mem_maximalIdeal_iff x hf).mpr (Or.inr (by omega))
    have h := x.algebraMap_evalAt hx hf
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr hmem, map_eq_zero] at h
    exact h

end EvalZeroIffOrdPos.KerX

open EvalZeroIffOrdPos.KerX in
theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : Place K F) (hx : x.IsRational) {f : F} (hf0 : f ≠ 0) (hf : f ∈ x.toValuationSubring) :
    x.evalAt f = 0 ↔ 1 ≤ x.ord f := evalAt_eq_zero_iff_one_le_ord x hx hf0 hf
end S_AlgebraicCurve_Place_evalAt_eq_zero_iff_one_le_ord
end FermatProofs
section
open AlgebraicCurve

theorem AlgebraicCurve.Place.evalAt_eq_zero_iff_one_le_ord
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : Place K F) (hx : x.IsRational) {f : F} (hf0 : f ≠ 0) (hf : f ∈ x.toValuationSubring) :
    x.evalAt f = 0 ↔ 1 ≤ x.ord f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_evalAt_eq_zero_iff_one_le_ord.solution
end
