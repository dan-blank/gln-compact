import Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.EulerProducts
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.EulerProducts
import Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Functoriality.SmallRank.LFunctions.LocalFactors.LaurentEntire
import Functoriality.SmallRank.LFunctions.LocalFactors.IdealEigenvectors
import Functoriality.SmallRank.LFunctions.LocalFactors.RationalSeries
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem near_mul {a b : ℂ} {A B : ℝ} (ha : ‖a - 1‖ ≤ Real.exp A - 1) (hb : ‖b - 1‖ ≤ Real.exp B - 1) :
    ‖a * b - 1‖ ≤ Real.exp (A + B) - 1 := by
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  have := mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  rw [e, Real.exp_add]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul]; nlinarith
theorem norm_multiset_prod_sub_one_le (s : Multiset ℂ) {A : ℝ} (h : ∀ a ∈ s, ‖a - 1‖ ≤ Real.exp A - 1) :
    ‖s.prod - 1‖ ≤ Real.exp (s.card * A) - 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact near_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem poly_near {Q : Polynomial ℂ} {d : ℕ} {x : ℂ} {y : ℝ} (h0 : Q.eval 0 = 1) (hd : Q.natDegree ≤ d)
    (hy0 : 0 ≤ y) (hy : y < 1) (hr : ∀ r, Q.eval r = 0 → ‖x‖ ≤ y * ‖r‖) :
    Q.eval x ≠ 0 ∧ ‖Q.eval x - 1‖ ≤ Real.exp (d * y) - 1 := by
  have hr0 : ∀ r ∈ Q.roots, Q.eval r = 0 ∧ r ≠ 0 := fun r h =>
    ⟨Polynomial.isRoot_of_mem_roots h, fun e => by
      have : Q.eval r = 0 := Polynomial.isRoot_of_mem_roots h
      rw [e, h0] at this; exact one_ne_zero this⟩
  constructor
  · intro h
    have : x = 0 := norm_eq_zero.1 (by nlinarith [hr x h, norm_nonneg x])
    rw [this, h0] at h; exact one_ne_zero h
  have e : Q.eval x = (Q.roots.map fun r => 1 - x / r).prod := by
    rw [(IsAlgClosed.splits Q).eval_eq_prod_roots] at h0 ⊢
    refine Eq.trans ?_ ((congrArg (· * (Q.roots.map fun r => 1 - x / r).prod) h0).trans (one_mul _))
    rw [mul_assoc, ← Multiset.prod_map_mul]
    congr 2
    refine Multiset.map_congr rfl fun r h => ?_
    have := (hr0 r h).2
    field_simp; ring
  rw [e]
  refine (norm_multiset_prod_sub_one_le _ (A := y) fun a ha => ?_).trans ?_
  · obtain ⟨r, h, rfl⟩ := Multiset.mem_map.1 ha
    rw [sub_sub_cancel_left, norm_neg, norm_div]
    exact (div_le_of_le_mul₀ (norm_nonneg _) hy0 (hr r (hr0 r h).1)).trans
      (by linarith [Real.add_one_le_exp y])
  · have : ((Q.roots.map fun r => 1 - x / r).card : ℝ) ≤ d := by
      rw [Multiset.card_map]; exact_mod_cast Q.card_roots'.trans hd
    gcongr
theorem hasProd_inv {V : Type} {a : V → ℂ} {u : V → ℝ} (hu : Summable u) (h : ∀ v, ‖a v - 1‖ ≤ u v)
    (h0 : ∀ v, a v ≠ 0) : Multipliable a ∧ ∏' v, a v ≠ 0 ∧ HasProd (fun v => (a v)⁻¹) (∏' v, a v)⁻¹ := by
  have hs : Summable fun v => ‖a v - 1‖ := hu.of_nonneg_of_le (fun _ => norm_nonneg _) h
  have h1 : Multipliable a := by simpa using multipliable_one_add_of_summable hs
  have h2 : ∏' v, a v ≠ 0 := by
    simpa using tprod_one_add_ne_zero_of_summable (f := fun v => a v - 1) (by simpa using h0) hs
  refine ⟨h1, h2, ?_⟩
  have := Filter.Tendsto.inv₀ h1.hasProd h2
  simpa only [HasProd, Finset.prod_inv_distrib] using this
variable {T : Finset (Pf F S0)} {b0 ς : ℝ} {sg : ℤ} {ℓ : Pf F S0 → ℂ → ℂ}
end SymplecticTransfer.AbstractUnfolding
end
end
