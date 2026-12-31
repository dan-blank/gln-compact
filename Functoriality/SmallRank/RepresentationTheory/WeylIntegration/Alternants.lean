import Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SatakeDensityComparison
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F]

theorem unif_ex (v : Pl F) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have h0 : (π : v.adicCompletion F) ≠ 0 := by
    intro h
    have := v.valuedAdicCompletion_eq_valuation' π
    rw [h, map_zero, hπ] at this
    exact WithZero.exp_ne_zero this.symm
  refine ⟨Units.mk0 _ h0, ?_⟩
  show Valued.v (π : v.adicCompletion F) = _
  rw [v.valuedAdicCompletion_eq_valuation' π, hπ]

theorem q_pos (v : Pl F) : 0 < q v := by
  unfold q
  have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

theorem multiset_eq_of_esymm_eq₃ {a b : Multiset ℂ} (hc : a.card = b.card) (he : ∀ i ≤ a.card, a.esymm i = b.esymm i) : a = b := by
  have hp : (a.map fun r => X + C r).prod = (b.map fun r => X + C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, ← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have e : ∀ s : Multiset ℂ, (s.map fun r => X + C r).prod = ((s.map Neg.neg).map fun r => X - C r).prod := by
    intro s
    rw [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp [sub_eq_add_neg]
  have := congrArg Polynomial.roots hp
  rw [e, e, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective neg_injective this

theorem satake_parameter_unique : SatakeParameterUnique := fun F _ _ f v a b ha hb => by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨g, hg⟩ : ∃ g, f.φ g ≠ 0 := Function.ne_iff.1 f.cusp.ne
  refine multiset_eq_of_esymm_eq₃ (ha.1.trans hb.1.symm) fun i hi => ?_
  have hi' : i ≤ f.n := ha.1 ▸ hi
  have e := (ha.2.2 ϖ hϖ i hi' g).symm.trans (hb.2.2 ϖ hϖ i hi' g)
  have hq : (√(RamanujanSelberg.q v) : ℂ) ^ (i * (f.n - i)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (q_pos v)).ne')
  exact mul_left_cancel₀ hq (mul_right_cancel₀ hg e)

end SatakeDensityComparison
end SchurFunctorLifts
end
end
section
open NumberField IsDedekindDomain Filter Topology Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SatakeDensityComparison
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem infinite_places₃ : Infinite (RamanujanSelberg.Pl F) := by
  choose v hv hl using fun p : Nat.Primes => have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  refine Infinite.of_injective (fun p : Nat.Primes => (⟨v p, (hv p).isPrime, have := hl p
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (by simpa using p.2.ne_zero) _⟩ : RamanujanSelberg.Pl F)) fun p q e => ?_
  have e' : v p = v q := congrArg (·.asIdeal) e
  have := (hl p).over.trans (e' ▸ (hl q).over.symm)
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at this
  exact Subtype.ext (by simpa using this)

end SatakeDensityComparison
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
open SatakeDensityComparison

theorem satUq : SatakeParameterUnique := satake_parameter_unique

end SchurFunctorLifts
end
end
