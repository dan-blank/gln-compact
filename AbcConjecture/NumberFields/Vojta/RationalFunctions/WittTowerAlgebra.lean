module
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement
public import AbcConjecture.NumberFields.SharpDiscriminant.ProductFormula.ThreeStepElimination
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.PowerSubstitution
public import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.V.Rational.StagesAlgebraBasic
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Master

section bars
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def botVar (m : ℕ) (l : ι) : Var fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem uni_coeff_zero_succ (m : ℕ) (l : ι) :
    (uni p (fun _ : ι => m + 1) K l).coeff 0 = X (botVar m l) := by
  simp only [uni, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem bar_X_succ (m : ℕ) (l : ι) :
    bar p (fun _ : ι => m + 1) K (X l) = X (botVar m l) ^ p ^ m := by
  rw [bar, aeval_X, uni_coeff_zero_succ, Nat.add_sub_cancel]

theorem cast_pow_mul_varDegree_botVar (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * dv p (botVar m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [dv, botVar, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeff_zero_pow_mem_null₀ (m : ℕ) {κ : Type} (r : Pt p κ (O K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ null₀ p K (m + 1) k r := by
  have hd : deg p (1 : κ → ℝ)
      (Finsupp.single (botVar m i) (p ^ m)) = 1 := by
    rw [deg, Finsupp.weight_single, nsmul_eq_mul]
    exact cast_pow_mul_varDegree_botVar m 1 i
  have hs : ∀ a ∈ (X (botVar m i) ^ p ^ m :
      O K fun _ : κ => m + 1).support, a = Finsupp.single (botVar m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (botVar m i) ^ p ^ m, Submodule.mem_inf.2 ⟨mem_dGe.2 fun a ha => ?_, mem_dLe.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (botVar m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem bar_mem_dLe_mul_totalDegree (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    bar p (fun _ : ι => m + 1) K F ∈ weightedDegreeLE p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_dLe.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Elimination.exists_of_mem_support
    (f := fun l => botVar m l) (e := fun _ => p ^ m)
    (fun l => bar_X_succ m l) hb
  have hw : deg p τ (Elimination.up (fun l => botVar m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    Elimination.weight_up (fun l => cast_pow_mul_varDegree_botVar m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end bars

section frobenius
variable {p : ℕ} [Fact p.Prime]

def botPow (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem botPow_apply (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    botPow R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem botPow_eval₂_uni {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    botPow (O K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => uni p (fun _ : ι => m + 1) K (y l)) P) =
      bar p (fun _ : ι => m + 1) K (rename y (map (botPow K m) P)) := by
  have h : (botPow (O K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => uni p (fun _ : ι => m + 1) K (y l)) =
      (bar p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (botPow K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, botPow_apply, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, bar, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', botPow_apply, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, bar, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem denBar_eq_bar {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    denBar p K (m + 1) (β := β) den = bar p _ K (rename Sum.inl (map (botPow K m) den)) := by
  rw [← botPow_eval₂_uni m Sum.inl den, botPow_apply, denBar, wittEval, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem xBar_eq_bar {α β : Type} (n : ℕ) (a : α) : xBar p K n (β := β) a = bar p _ K (X (.inl a)) := by
  rw [xBar, bar, aeval_X]

theorem bar_rel_mem_null₀ {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k) (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    bar p (fun _ : ι => m + 1) K (rename (y q) (map (botPow K m) (Rel q))) ∈
      null₀ p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => uni p (fun _ : ι => m + 1) K (y q l)) (Rel q)) := by
  rw [← botPow_eval₂_uni, botPow_apply]
  exact coeff_zero_pow_mem_null₀ m _ k q hk

theorem totalDegree_map_le {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem bar_X_mem_dLe {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    bar p (fun _ : ι => m + 1) K (X l) ∈ weightedDegreeLE p _ K τ (τ l) := by
  have h := bar_mem_dLe_mul_totalDegree (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pull_C {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem map_pull_uni {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (uni p (fun _ : σ => n) K l) = uni p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (uni p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [uni, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact ev_X _ _
  · simp only [uni, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem map_pull_eval₂ {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ) (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => uni p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => uni p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pull_C]
  · funext l
    exact map_pull_uni n e (y l)
end pull

section products
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem pow_sub_pow_mem {M : Submodule K (O K dep)} {x y : O K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weightedDegreeLE p dep K 1 c)
    (hy : y ∈ weightedDegreeLE p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * weightedDegreeLE p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine dLe_mono_right ?_ (dLe_mul (dLe_pow hx i) (dLe_pow hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

end products

end AbcNumberFields.V.Rational.StagesAlgebraBasic
