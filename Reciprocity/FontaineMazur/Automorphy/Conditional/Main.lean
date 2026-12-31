import Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Main
import ForMathlib.Compatibility.MemLp
import Reciprocity.FontaineMazur.Automorphy.Conditional.Hypothesis

open NumberField IsDedekindDomain Filter Topology MeasureTheory
open scoped Pointwise

namespace FontaineMazurTheory

namespace Automorphy.OtherFields

open Completion Character Character.Euler Traces.Galois

section

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ w : ℕ} [Fact ℓ.Prime]
  {bad : Finset ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {v : Place F} {φ φ' : Gal(Ω/ℚ)} {Z : Completion.System F}

theorem sum_inducedAt (Z : Completion.System F) (v : Place ℚ) (i : ℕ) :
    ((inducedAt Z v).map (· ^ i)).sum = ∑ u ∈ primesAbove F {v.residueChar}, residueDegree u * powerSum (residueDegree u) (Z u) i := by
  rw [inducedAt, show {u : Place F | u.under (𝓞 ℚ) = v} = ↑(primesAbove F {v.residueChar}) from
    Set.ext fun u => Descent.under_eq_iff.trans mem_primesAbove_singleton.symm, finsum_mem_coe_finset]
  refine (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => z ^ i)) _ _).trans (Finset.sum_congr rfl fun u _ => ?_)
  change (((Z u).bind (Polynomial.nthRoots (residueDegree u))).map (· ^ i)).sum = _
  simp only [Multiset.map_bind, Multiset.sum_bind, Poles.sum_nthRoots (residueDegree_pos u), powerSum]
  split_ifs <;> simp [Multiset.sum_map_mul_left]

variable [IsAlgClosed Ω]

end

end Automorphy.OtherFields

end FontaineMazurTheory
