module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointGeneric
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointStatements
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.EtaleRelations

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst RelativeLift)
open Fintype (card)
open SheetAtPointGeneric SheetAtPointParts
open AbcNumberFields.V.EffSharp.Adjunction (EtaleRelativeOf.ht_nonneg)

namespace SheetAtPointOfParts

theorem add_two_sq_le_of_polyDominating {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

theorem boundedPoly_mono {γ : Type} {n n' : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : BoundedPoly n P) (hn : n ≤ n') :
    BoundedPoly n' P :=
  ⟨h.1.trans hn, fun k => BoundedLaws.bounded_mono hn (h.2 k)⟩

theorem boundedPoly_derivative {γ : Type} {n : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : BoundedPoly n P) :
    BoundedPoly (2 * n) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ n
  · have hC : Bounded n (MvPolynomial.C ((k : ℤ) + 1) : MvPolynomial γ ℤ) :=
      BoundedLaws.bounded_C (by
        have : k + 1 < 2 ^ n := Nat.lt_two_pow_self.trans_le' hk |>.trans_le le_rfl
        omega)
    have := BoundedLaws.bounded_mul (h.2 (k + 1)) hC
    rw [two_mul]
    convert this using 1
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega), zero_mul]
    exact BoundedLaws.bounded_zero _

theorem derivative_ne_zero {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hmon : W.Monic) (hW0 : evalRoot c T ϑ W = 0)
    (hmin : AbcNumberFields.V.FrameModel.IsMinimal c T ϑ W) : evalRoot c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have hW1 : W = 1 := hmon.natDegree_eq_zero.1 (by omega)
    subst hW1
    simp [evalRoot] at hW0
  have := hmin _ (Polynomial.degree_derivative_lt hmon.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hmon.coeff_natDegree, one_mul] at this
  simp only [evalAt, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem bounded_of_rename {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {Q : MvPolynomial σ ℤ}
    (h : Bounded g (rename f Q)) : Bounded g Q :=
  BoundedLaws.bounded_of_coeff_eq (Finsupp.mapDomain f) (Finsupp.mapDomain_injective hf)
    (fun b => (coeff_rename_mapDomain f hf Q b).symm) (fun b => by rw [Finsupp.degree_mapDomain]) h

theorem evalRoot_cleared_unit {γ ι S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : IsUnit (evalRoot c t θ B)) :
    evalRoot c t θ (cleared B A f) = evalRoot c t θ B ^ f.totalDegree *
      aeval (fun l => evalRoot c t θ (A l) * Ring.inverse (evalRoot c t θ B)) f := by
  set b := evalRoot c t θ B
  have hbv : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel _ hB
  simp only [cleared, evalRoot, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [evalAt, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  have hdeg : ∑ i ∈ α.support, α i = α.degree := rfl
  rw [hdeg]
  have key : b ^ f.totalDegree * Ring.inverse b ^ α.degree = b ^ (f.totalDegree - α.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hbv, one_pow, mul_one]
  change _ * b ^ (f.totalDegree - α.degree) = _
  rw [← key]
  ring

end SheetAtPointOfParts
end AbcNumberFields.V.Four
