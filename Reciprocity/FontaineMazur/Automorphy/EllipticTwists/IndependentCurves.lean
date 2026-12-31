import Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Forms
import Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Main
import Reciprocity.FontaineMazur.EllipticCurves.SatoTate.IntegralJInvariant
import Reciprocity.FontaineMazur.Automorphy.EllipticTwists.InnerProducts
import Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Means

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

variable {F : Type} [Field F] [NumberField F] {W W' : WeierstrassCurve (𝓞 F)} {u : Place F} {bad : Finset ℕ}

theorem hasInner_inducedAt_of_one_mem (induction : RamanujanSelberg.C1 ℚ F) (change : RamanujanSelberg.BaseChangeExists ℚ F) {Z : Completion.System F} (h : IsAutomorphic bad Z)
    (ramified : ramifiedPrimes F ⊆ bad) (one : HasInner (traces Z) (traces Z) 1) (good : u.residueChar ∉ bad) (degree : residueDegree u = 1)
    (mem : ∀ v : Place F, v.residueChar = u.residueChar → (1 ∈ Z v ↔ v = u)) : HasInner (traces (inducedAt Z)) (traces (inducedAt Z)) 1 := by
  have induced := h.induce induction ramified
  obtain ⟨m, inner⟩ := induced.exists_inner induced
  have le := Multiset.count_le_of_le 1 (h.nsmul_le (induced.restrict change) one (hasInner_restriction_iff.2 inner) good)
  have count : (restriction F (inducedAt Z) u).count 1 = (Z u).count 1 := by
    have above : {v : Place F | v.under (𝓞 ℚ) = u.under (𝓞 ℚ)} = ↑(primesAbove F {u.residueChar}) :=
      Set.ext fun v => by rw [Set.mem_setOf, under_eq_iff, ← under_eq_iff.1 (rfl : u.under (𝓞 ℚ) = _), Finset.mem_coe, mem_primesAbove_singleton]
    simp only [restriction, degree, pow_one, Multiset.map_id']
    rw [inducedAt, above, finsum_mem_coe_finset, Multiset.count_sum', Finset.sum_eq_single_of_mem u (mem_primesAbove_singleton.2 rfl)]
    · change ((Z u).bind fun z => Polynomial.nthRoots (residueDegree u) z).count 1 = _
      simp [degree, Polynomial.nthRoots, Multiset.bind_singleton _ fun z : ℂ => z]
    · refine fun v hv ne => Multiset.count_eq_zero.2 fun k => ne ((mem v (mem_primesAbove_singleton.1 hv)).1 ?_)
      obtain ⟨z, hz, root⟩ := Multiset.mem_bind.1 k
      rwa [← (Polynomial.mem_nthRoots (residueDegree_pos v)).1 root, one_pow] at hz
  rw [count, Multiset.count_nsmul, mul_le_iff_le_one_left (Multiset.count_pos.2 ((mem u rfl).2 rfl))] at le
  rwa [le_antisymm (induced.one_le inner) (mod_cast le)]

end FontaineMazurTheory.Automorphy.EllipticTwists
