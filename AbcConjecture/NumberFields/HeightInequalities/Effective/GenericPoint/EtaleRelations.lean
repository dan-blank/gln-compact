module
public import AbcConjecture.NumberFields.Vojta.EffectiveSharp.RationalAdjunction
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes
public import AbcConjecture.NumberFields.HeightInequalities.Effective.Size.LowestCoefficientVanishes

public section

noncomputable section
namespace AbcNumberFields.V.EffSharp.Adjunction
open AbcVojtaHyperbolicity MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities
open Fintype (card)

namespace EtaleRelativeOf

def paramSplit {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem subst_eq_map {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (paramSplit Q) := by
  unfold subst paramSplit
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem coeff_subst {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((paramSplit Q).coeff m) := by
  rw [subst_eq_map, coeff_map]
  rfl

theorem paramSplit_coeff_eq_zero {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (paramSplit Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree := le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [paramSplit, BoundedLaws.coeff_coeff_sumAlgEquiv] using key

theorem bounded_paramSplit_coeff {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ} (hQ : Bounded g Q)
    (m : ι →₀ ℕ) : Bounded g ((paramSplit Q).coeff m) :=
  BoundedLaws.bounded_coeff_sumAlgEquiv (BoundedLaws.bounded_rename hQ _) m

theorem sum_eq_sum_off {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

def exponent {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem exponent_injective {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (exponent : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [exponent] using DFunLike.congr_fun h j)

def linearRelation {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (exponent β) (a β)

theorem coeff_exponent {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (linearRelation a).coeff (exponent β) = a β := by
  classical
  rw [linearRelation, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (exponent_injective h) hβ'
  · simp

theorem aeval_linearRelation {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A] [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (linearRelation a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [linearRelation, aeval_monomial, Finsupp.prod_fintype, exponent, Algebra.smul_def]

theorem linearRelation_ne_zero {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : linearRelation a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := coeff_exponent a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)


theorem exists_kernel {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F] (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0) (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (exponent m)
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have hme : m = exponent fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [exponent]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [hme]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

end EtaleRelativeOf
end AbcNumberFields.V.EffSharp.Adjunction
