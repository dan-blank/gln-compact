import Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
open MeasureTheory Filter Topology Function
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
theorem hfs {ι M : Type} [One M] {f : ι → M} (h : ∀ᶠ i in cofinite, f i = 1) : HasFiniteMulSupport f :=
  eventually_cofinite.1 h
theorem fp_norm {ι : Type} {f : ι → ℂ} (hf : ∀ᶠ i in cofinite, f i = 1) :
    ‖∏ᶠ i, f i‖ = ∏ᶠ i, ‖f i‖ := map_finprod (normHom : ℂ →*₀ ℝ) (hfs hf)
theorem fp_cpow {ι : Type} {f : ι → ℝ} (hf : ∀ᶠ i in cofinite, f i = 1) (h0 : ∀ i, 0 ≤ f i) (s : ℂ) :
    ∏ᶠ i, (f i : ℂ) ^ s = ((∏ᶠ i, f i : ℝ) : ℂ) ^ s := by
  classical
  have h1 : (mulSupport f).Finite := hfs hf
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := h1.toFinset) (by
      intro i hi; simp only [Set.Finite.coe_toFinset]; intro e; exact hi (by simp [e])),
    finprod_eq_prod _ h1]
  induction h1.toFinset using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (h0 a) (Finset.prod_nonneg fun i _ => h0 i)]
theorem fp_rpow {ι : Type} {f : ι → ℝ} (hf : ∀ᶠ i in cofinite, f i = 1) (h0 : ∀ i, 0 ≤ f i) (s : ℝ) :
    ∏ᶠ i, f i ^ s = (∏ᶠ i, f i) ^ s := by
  have h1 : (mulSupport f).Finite := hfs hf
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := h1.toFinset) (by
      intro i hi; simp only [Set.Finite.coe_toFinset]; intro e; exact hi (by simp [e])),
    finprod_eq_prod _ h1, Real.finsetProd_rpow _ _ fun i _ => h0 i]
theorem tprod_continuous_and_bounded {ι : Type} {l : ι → ℝ → ℂ} {u : ι → ℝ} (hu : Summable u) (hc : ∀ i, Continuous (l i))
    (h : ∀ i τ, ‖l i τ - 1‖ ≤ u i) :
    Continuous (fun τ => ∏' i, l i τ) ∧ ∃ C, ∀ τ, ‖∏' i, l i τ‖ ≤ C := by
  have u0 : ∀ i, 0 ≤ u i := fun i => (norm_nonneg _).trans (h i 0)
  have hb : ∀ τ (s : Finset ι), ‖∏ i ∈ s, l i τ‖ ≤ Real.exp (∑' i, u i) := fun τ s => by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun i => Real.exp (u i)) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans ?_
    · have := norm_add_le (l i τ - 1) 1
      have := Real.add_one_le_exp (u i)
      simp only [sub_add_cancel, norm_one] at *
      linarith [h i τ]
    · rw [← Real.exp_sum]; exact Real.exp_le_exp.2 (hu.sum_le_tsum _ fun i _ => u0 i)
  have hm : ∀ τ, Multipliable fun i => l i τ := fun τ => by
    have := Complex.multipliable_one_add_of_summable (f := fun i => l i τ - 1)
      (.of_norm_bounded hu (h · τ))
    simpa using this
  refine ⟨?_, _, fun τ => le_of_tendsto' (Tendsto.norm (hm τ).hasProd) (hb τ)⟩
  have := Summable.hasProdLocallyUniformlyOn_one_add (f := fun i τ => l i τ - 1) (K := Set.univ)
    isOpen_univ hu (.of_forall fun i τ _ => h i τ) fun i => ((hc i).sub continuous_const).continuousOn
  simp only [add_sub_cancel] at this
  exact continuousOn_univ.1 (this.continuousOn
    (.of_forall fun s => (continuous_finsetProd _ fun i _ => hc i).continuousOn))
end SymplecticTransfer.HeightsAndSections
