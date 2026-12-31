import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.EulerProducts
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Abstract
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
theorem tsum_pi_pow (a : ℤ → ℝ≥0∞) (n : ℕ) :
    ∑' μ : Fin n → ℤ, ∏ i, a (μ i) = (∑' m, a m) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℤ).tsum_eq, ENNReal.tsum_prod', pow_succ', ← ih]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
def halfPowMulPoly (D : ℕ) (t : ℝ) : ℝ := (1 / 2 : ℝ) ^ t * (1 + t) ^ D
theorem summable_halfPowMulPoly_abs (D : ℕ) : Summable fun m : ℤ => halfPowMulPoly D |(m : ℝ)| := by
  have h : Summable fun k : ℕ => halfPowMulPoly D k := by
    have := ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one D
      (r := (1 / 2 : ℝ)) (by norm_num))).mul_left 2
    refine this.congr fun k => ?_
    simp only [halfPowMulPoly, Real.rpow_natCast]; push_cast; ring
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)
theorem halfPowMulPoly_nonneg (D : ℕ) {t : ℝ} (h : 0 ≤ t) : 0 ≤ halfPowMulPoly D t := by unfold halfPowMulPoly; positivity
theorem halfPowMulPoly_sum_le_prod {ι : Type} (D : ℕ) (s : Finset ι) (t : ι → ℝ) (h : ∀ i, 0 ≤ t i) :
    halfPowMulPoly D (∑ i ∈ s, t i) ≤ ∏ i ∈ s, halfPowMulPoly D (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [halfPowMulPoly]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i _ => h i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (halfPowMulPoly_nonneg D (h a)))
    have h1 := h a
    unfold halfPowMulPoly
    rw [Real.rpow_add (by norm_num), mul_mul_mul_comm, ← mul_pow]
    gcongr
    nlinarith [mul_nonneg h0 h1]
theorem tsum_halfPowMulPoly_ne_top₂ (D n : ℕ) :
    ∑' μ : Fin n → ℤ, ENNReal.ofReal (halfPowMulPoly D (∑ i, |(μ i : ℝ)|)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun μ : Fin n → ℤ =>
    ∏ i, ENNReal.ofReal (halfPowMulPoly D |(μ i : ℝ)|)) fun μ => ?_)
  · rw [tsum_pi_pow fun m => ENNReal.ofReal (halfPowMulPoly D |(m : ℝ)|),
      ← ENNReal.ofReal_tsum_of_nonneg (fun m => halfPowMulPoly_nonneg D (abs_nonneg _)) (summable_halfPowMulPoly_abs D)]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  · rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => halfPowMulPoly_nonneg D (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (halfPowMulPoly_sum_le_prod D _ _ fun i => abs_nonneg _)
theorem dom_lower {m : ℕ} {μ : Fin (m + 1) → ℤ} {c : ℤ} {L : ℕ}
    (h : ∀ i j : Fin (m + 1), (j : ℕ) = i + 1 → μ j - c ≤ μ i) (hL : -(L : ℤ) ≤ μ (Fin.last m)) (i) :
    -((L : ℤ) + (m + 1) * |c|) ≤ μ i := by
  have key : ∀ i : Fin (m + 1), -((L : ℤ) + (m - (i : ℕ)) * |c|) ≤ μ i := by
    intro i
    induction i using Fin.reverseInduction with
    | last => simpa using hL
    | cast i ih =>
      have := h i.castSucc i.succ (by simp)
      have h2 := le_abs_self c
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      push_cast at ih
      nlinarith
  have := key i
  have h3 : (0 : ℤ) ≤ ((i : ℕ) + 1) * |c| := by positivity
  nlinarith
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
  {M : Mp n v χ} {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)}
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {σ0 : Sigma0 F S0 n κ}
theorem SmoothC.cont' {α : Sp n ℝ → ℂ} (h : SmoothC α) : Continuous α := by
  obtain ⟨-, a, ha, e⟩ := h
  rw [funext e]
  exact ha.continuous.comp (continuous_pi fun i => continuous_pi fun j => continuous_symplectic_entry i j)
theorem IsAdelicTestFunction.bd {α : GA F S0 n → ℂ} (h : IsAdelicTestFunction α) : Measurable α ∧ ∃ (Ω : Set (GA F S0 n)) (c : ℝ≥0∞),
    IsCompact Ω ∧ c ≠ ⊤ ∧ ∀ x, ‖α x‖ₑ ≤ Ω.indicator (fun _ => c) x := by
  obtain ⟨a, J, ha, ho, hc, e⟩ := h
  have c1 : Continuous fun g : GA F S0 n => ∏ w, a w (g.1.1 w) := continuous_finsetProd _ fun w _ =>
    (ha w).cont'.comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
  have c2 : Continuous fun g : GA F S0 n => (g.1.2, g.2) := by fun_prop
  refine ⟨?_, ?_⟩
  · rw [funext e]
    exact c1.measurable.mul ((measurable_one.indicator ho.measurableSet).comp c2.measurable)
  have c3 : Continuous fun p : (InfinitePlace F → Sp n ℝ) × (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) =>
    (((p.1, p.2.1), p.2.2) : GA F S0 n) := by fun_prop
  have hΩ := ((isCompact_univ_pi fun w => (ha w).1.isCompact).prod hc).image c3
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn c1.continuousOn
  refine ⟨_, ENNReal.ofReal C, hΩ, ENNReal.ofReal_ne_top, fun x => ?_⟩
  by_cases h0 : α x = 0
  · simp [h0]
  rw [e] at h0
  have hJ : (x.1.2, x.2) ∈ (J : Set _) := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h0)
  have hx : x ∈ (fun p : (InfinitePlace F → Sp n ℝ) × (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) =>
      (((p.1, p.2.1), p.2.2) : GA F S0 n)) '' ((Set.univ.pi fun w => tsupport (a w)) ×ˢ (J : Set _)) :=
    ⟨(x.1.1, (x.1.2, x.2)), ⟨fun w _ => subset_tsupport _
      (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) w (Finset.mem_univ _)), hJ⟩, rfl⟩
  rw [Set.indicator_of_mem hx, e, Set.indicator_of_mem hJ, Pi.one_apply, mul_one, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x hx)
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.PoincareSeriesBound
open AdelicSymplecticBasics AbstractUnfolding
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n}
theorem count (h : StCount (F := F) S0 n) {Ω : Set (GA F S0 n)} (hΩ : IsCompact Ω) : ∃ C r : ℝ, 0 ≤ C ∧
    ∀ g y : GA F S0 n, ∑' γ : ΓG S0 n, {y | g⁻¹ * y ∈ Ω}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y) ≤
      ENNReal.ofReal (C * |(1 + htA g) ^ r|) := by
  obtain ⟨C, r, h⟩ := h Ω hΩ
  refine ⟨|C|, r, abs_nonneg _, fun g y => ?_⟩
  let e : Sp n F ≃ ΓG S0 n := Equiv.ofBijective (fun γ => ⟨ιG S0 γ⁻¹, mem_ΓG.2 ⟨_, rfl⟩⟩)
    ⟨fun a b e => inv_injective (ιG_injective (congrArg Subtype.val e)), fun γ => by
      obtain ⟨a, ha⟩ := mem_ΓG.1 γ.2
      exact ⟨a⁻¹, Subtype.ext (by simpa using ha)⟩⟩
  rw [← e.tsum_eq]
  have : ∀ γ, {y | g⁻¹ * y ∈ Ω}.indicator (fun _ => (1 : ℝ≥0∞)) ((e γ).1⁻¹ * y) =
      {γ : Sp n F | g⁻¹ * ιG S0 γ * y ∈ Ω}.indicator (fun _ => 1) γ := fun γ => by
    show Set.indicator _ _ ((ιG S0 γ⁻¹)⁻¹ * y) = _
    rw [ιG_inv, inv_inv]
    exact Set.indicator_eq_indicator (by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mul_assoc]) rfl
  simp only [this]
  rw [← tsum_subtype, ENNReal.tsum_set_one, ← (h g y).1.cast_ncard_eq, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast, ← abs_mul]
  exact ENNReal.ofReal_le_ofReal ((h g y).2.trans (le_abs_self _))
end SymplecticTransfer.PoincareSeriesBound
end
end
