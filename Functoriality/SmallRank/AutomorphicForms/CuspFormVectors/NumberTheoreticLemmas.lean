import Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical
noncomputable section
namespace RamanujanSelberg.CuspFormVectorClauses
abbrev P (F : Type) [Field F] := HeightOneSpectrum (𝓞 F)
variable {F : Type} [Field F] [NumberField F]

variable {K : Type} [Field K] [NumberField K] [Algebra F K]
def ovE (v : P F) : {w : P K | w.under (𝓞 F) = v} ≃ v.asIdeal.primesOver (𝓞 K) where
  toFun w := ⟨w.1.asIdeal, w.1.isPrime, ⟨(congrArg (·.asIdeal) w.2).symm⟩⟩
  invFun Q := ⟨⟨Q.1, Q.2.1, have := Q.2.2; Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1⟩,
    HeightOneSpectrum.ext Q.2.2.over.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem finite_setOf_under_eq₂ (v : P F) : {w : P K | w.under (𝓞 F) = v}.Finite :=
  have := v.isMaximal
  have : Finite (v.asIdeal.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).to_subtype
  Finite.of_equiv _ (ovE v).symm
theorem sum_f (v : P F) (h : ∀ w : P K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ w ∈ (finite_setOf_under_eq₂ (K := K) v).toFinset, w.asIdeal.inertiaDeg (𝓞 F) = Module.finrank F K := by
  have := v.isMaximal
  let _ : Fintype (v.asIdeal.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).fintype
  let _ := (finite_setOf_under_eq₂ (K := K) v).fintype
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal,
    Finset.sum_subtype (p := (· ∈ {w : P K | w.under (𝓞 F) = v})) _ (fun _ => Set.Finite.mem_toFinset _)]
  refine Fintype.sum_equiv (ovE v) _ _ fun w => ?_
  change _ = w.1.asIdeal.ramificationIdx (𝓞 F) * _
  rw [h _ w.2, one_mul]; rfl
theorem eventually_cofinite_forall_under_eq₂ {p : P K → Prop} (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : P F in cofinite, ∀ w : P K, w.under (𝓞 F) = v → p w := by
  filter_upwards [((eventually_cofinite.1 h).image fun w : P K => w.under (𝓞 F)).compl_mem_cofinite] with v hv w hw
  by_contra c
  exact hv ⟨w, c, hw⟩
theorem eventually_cofinite_under₆ {p : P F → Prop} (h : ∀ᶠ v in cofinite, p v) : ∀ᶠ w : P K in cofinite, p (w.under (𝓞 F)) :=
  (Filter.Tendsto.cofinite_of_finite_preimage_singleton (f := fun w : P K => w.under (𝓞 F))
    fun v => (finite_setOf_under_eq₂ v).to_subtype).eventually h
theorem e_ae : ∀ᶠ w : P K in cofinite, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))).compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)
theorem card_nth (f : ℕ) (a : ℂ) : (nthRoots f a).card = f := by
  rw [nthRoots, IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
theorem prod_nth (f : ℕ) (hf : 0 < f) (a : ℂ) : ((nthRoots f a).map fun b => X - C b).prod = X ^ f - C a :=
  prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_X_pow_sub_C a hf.ne') IsAlgClosed.card_roots_eq_natDegree
end RamanujanSelberg.CuspFormVectorClauses
