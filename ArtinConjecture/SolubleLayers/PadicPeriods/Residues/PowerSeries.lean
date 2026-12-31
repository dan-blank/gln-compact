import ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.ShnirelmanIntegral
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase
set_option linter.unusedSectionVars false
variable {C σ : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [Fintype σ] [DecidableEq σ]
  {r r' : ℝ} {a b : MvPowerSeries σ C} {z w : σ → C}

def mo (z : σ → C) (m : σ →₀ ℕ) : C := ∏ i, z i ^ m i

theorem sumAt_eq : sumAt a z = ∑' m, a.coeff m * mo z m := by simp [sumAt, mo]

theorem norm_monomial_le_pow_degree₂ (h : ‖z‖ ≤ r) (m) : ‖mo z m‖ ≤ r ^ m.degree := by
  rw [mo, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [norm_pow]; gcongr with i; exact (norm_le_pi_norm z i).trans h

theorem norm_term (h : ‖z‖ ≤ r) (c : C) (m) : ‖c * mo z m‖ ≤ ‖c‖ * r ^ m.degree := by
  rw [norm_mul]; gcongr; exact norm_monomial_le_pow_degree₂ h m

theorem monomial_smul_eq_pow_degree_mul (t : C) (m) : mo (t • z) m = t ^ m.degree * mo z m := by
  simp [mo, mul_pow, Finset.prod_mul_distrib, Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]

theorem hasSum_at (h : ConvOn r a) (hz : ‖z‖ ≤ r) : HasSum (fun m => a.coeff m * mo z m) (sumAt a z) := by
  rw [sumAt_eq]; exact (summable_of_le h fun m => norm_term hz _ m).hasSum

theorem conv_mono (h : ConvOn r a) (h0 : 0 ≤ r') (k : r' ≤ r) : ConvOn r' a :=
  squeeze_zero (fun _ => by positivity) (fun _ => by gcongr) h

theorem conv_add (h0 : 0 ≤ r) (c : C) (ha : ConvOn r a) (hb : ConvOn r b) : ConvOn r (c • a + b) := by
  refine squeeze_zero (fun _ => by positivity) (fun m => ?_) (by simpa using (Tendsto.const_mul ‖c‖ ha).add hb)
  rw [← mul_assoc, ← add_mul, ← norm_mul]; gcongr; exact norm_add_le _ _

theorem sumAt_add (c : C) (ha : ConvOn r a) (hb : ConvOn r b) (hz : ‖z‖ ≤ r) :
    sumAt (c • a + b) z = c * sumAt a z + sumAt b z := by
  rw [← (((hasSum_at ha hz).mul_left c).add (hasSum_at hb hz)).tsum_eq, sumAt_eq]; simp [add_mul, mul_assoc]

theorem conv_zero : ConvOn r (0 : MvPowerSeries σ C) := by simp [ConvOn, tendsto_const_nhds]
@[simp] theorem sumAt_zero : sumAt 0 z = 0 := by simp [sumAt]

theorem conv_bdd (h : ConvOn r a) : ∃ M, 0 ≤ M ∧ ∀ m, ‖a.coeff m‖ * r ^ m.degree ≤ M := by
  obtain ⟨M, hM⟩ := Tendsto.bddAbove_range_of_cofinite h
  exact ⟨max M 0, by simp, fun m => le_max_of_le_left (hM ⟨m, rfl⟩)⟩

theorem prod_ind {A : Type} [CommMonoid A] (Q : A → ℕ → Prop) {x : σ → A} (h1 : Q 1 0)
    (h : ∀ y n i, Q y n → Q (x i * y) (n + 1)) (m : σ →₀ ℕ) : Q (∏ i, x i ^ m i) m.degree := by
  rw [Finsupp.degree_eq_sum]
  induction (Finset.univ : Finset σ) using Finset.induction with
  | empty => exact h1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    induction m i with
    | zero => simpa
    | succ k ih => rw [pow_succ', mul_assoc, add_right_comm]; exact h _ _ _ ih

theorem conv_lip (h : ConvOn r a) (h0 : 0 < r) :
    ∃ M, 0 ≤ M ∧ ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r → ‖sumAt a z - sumAt a w‖ ≤ M * ‖z - w‖ := by
  obtain ⟨M, M0, hM⟩ := conv_bdd h
  refine ⟨M / r, by positivity, fun z w hz hw => ?_⟩
  rw [← ((hasSum_at h hz).sub (hasSum_at h hw)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun m => ?_
  have := (prod_ind (x := fun i => (z i, w i)) (fun y n => ‖y.1‖ ≤ r ^ n ∧ ‖y.1 - y.2‖ ≤ r ^ n * (‖z - w‖ / r))
    (by simp; positivity) (fun y n i ⟨k, k'⟩ => by
      have hz := (norm_le_pi_norm z i).trans hz
      have hw := (norm_le_pi_norm w i).trans hw
      refine ⟨by rw [Prod.fst_mul, norm_mul, pow_succ']; gcongr, norm_sub_le_trans_ultrametric₂ (b := w i * y.1) ?_ ?_⟩
      · calc _ = ‖(z - w) i‖ * ‖y.1‖ := by simp [← sub_mul]
          _ ≤ ‖z - w‖ * r ^ n := by gcongr; exact norm_le_pi_norm _ i
          _ = _ := by field_simp; ring
      · rw [Prod.snd_mul, ← mul_sub, norm_mul, pow_succ', mul_assoc]; gcongr) m).2
  simp only [Prod.fst_prod, Prod.snd_prod, Prod.pow_mk] at this
  calc _ ≤ ‖a.coeff m‖ * r ^ m.degree * (‖z - w‖ / r) := by rw [← mul_sub, norm_mul, mul_assoc]; gcongr; exact this
    _ ≤ M * (‖z - w‖ / r) := by gcongr; exact hM m
    _ = _ := by ring

def affPow (g : Matrix σ σ C) (w : σ → C) (m : σ →₀ ℕ) : MvPolynomial σ C :=
  ∏ i, (∑ j, .C (g i j) * .X j + .C (w i)) ^ m i

theorem exists_subst (h : ConvOn r a) (h0 : 0 < r) {g : Matrix σ σ C} (hg : ∀ i j, ‖g i j‖ ≤ 1) (hw : ‖w‖ ≤ r) :
    ∃ b, ConvOn r b ∧ (∀ z, ‖z‖ ≤ r → sumAt a (g *ᵥ z + w) = sumAt b z) ∧
      ∀ k, b.coeff k = ∑' m, a.coeff m * (affPow g w m).coeff k := by
  have G m : ∀ k, ‖(affPow g w m).coeff k‖ ≤ r ^ m.degree / r ^ k.degree := by
    refine prod_ind (fun (P : MvPolynomial σ C) n => ∀ k, ‖P.coeff k‖ ≤ r ^ n / r ^ k.degree) (fun k => ?_) (fun P n i ih k => ?_) m
    · refine (congrArg norm (MvPolynomial.coeff_one k)).trans_le ?_; split
      · subst k; simp
      · rw [norm_zero]; positivity
    · simp only [add_mul, Finset.sum_mul, mul_assoc, MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      refine norm_add_le_of_le_ultrametric₄ (norm_sum_le_of_le_ultrametric (by positivity) fun j _ => nmul (hg i j) ?_) ?_
      · rw [MvPolynomial.coeff_X_mul']; split
        · next hj =>
          refine (ih _).trans_eq ?_
          conv_rhs => rw [← Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hj), map_add, Finsupp.degree_single,
            pow_succ, pow_succ, mul_div_mul_right _ _ h0.ne']
        · rw [norm_zero]; positivity
      · rw [norm_mul, pow_succ', mul_div_assoc]; gcongr; exacts [(norm_le_pi_norm w i).trans hw, ih k]
  let c (x : (σ →₀ ℕ) × (σ →₀ ℕ)) := a.coeff x.1 * (affPow g w x.1).coeff x.2
  have N : ∀ δ > 0, ∀ᶠ x in cofinite, ‖c x‖ * r ^ x.2.degree ≤ δ := fun δ hδ => by
    refine ((eventually_cofinite.1 (Tendsto.eventually_le_const hδ h)).biUnion fun m _ =>
      (affPow g w m).support.finite_toSet.image (m, ·)).subset fun x (hx : ¬ _ ≤ _) => Set.mem_biUnion (x := x.1)
        (fun k => hx (le_trans ?_ k)) ⟨x.2, MvPolynomial.mem_support_iff.2 fun e => hx (by simp [c, e, hδ.le]), rfl⟩
    rw [norm_mul, mul_assoc]; gcongr; exact (le_div_iff₀ (by positivity)).1 (G _ _)
  obtain ⟨b, hb⟩ : ∃ b : MvPowerSeries σ C, ∀ k, b.coeff k = ∑' m, c (m, k) := ⟨fun k => ∑' m, c (m, k), fun _ => rfl⟩
  refine ⟨b, (null_iff fun _ => by positivity).2 fun δ hδ => ?_, fun z hz => ?_, hb⟩
  · filter_upwards [((eventually_cofinite.1 (N δ hδ)).image Prod.snd).eventually_cofinite_notMem] with k hk
    rw [hb, ← le_div_iff₀ (by positivity)]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le fun m =>
      (le_div_iff₀ (by positivity)).2 (by_contra fun e => hk ⟨(m, k), e, rfl⟩)
  · have S : Summable (Function.uncurry fun m k => c (m, k) * mo z k) :=
      summable_of_le ((null_iff fun _ => by positivity).2 N) fun x => norm_term hz _ _
    simp only [sumAt_eq, hb, ← tsum_mul_right]
    rw [S.tsum_comm]
    refine tsum_congr fun m => ?_
    simp only [c, mul_assoc, tsum_mul_left]
    rw [tsum_eq_sum (s := (affPow g w m).support) (by simp +contextual)]
    simp only [mo, ← MvPolynomial.eval_eq']
    simp [affPow, Matrix.mulVec, dotProduct]

theorem norm_mulVec {g : Matrix σ σ C} (hg : ∀ i j, ‖g i j‖ ≤ 1) (z) : ‖g *ᵥ z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_sum_le_of_le_ultrametric (norm_nonneg _) fun j _ => nmul (hg i j) (norm_le_pi_norm z j)

end ArtinSoluble.P.LubinTateResidues
