import AbcConjecture.NumberFields.Calculus.StepStatements
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
import AbcConjecture.Foundations.WittJets.WittPolynomials.MonomialCount
import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem null_succ_eq (p : ℕ) [Fact p.Prime] (r : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → O (JetTheory.Kb p) fun _ : ι => n) (j : ℕ) :
    null p (JetTheory.Kb p) n k r τ γ U (j + 1) = null p (JetTheory.Kb p) n k r τ γ U j ⊔ newS p n k r τ γ U j :=
  rfl

theorem exists_newS_of_ev_ne (p : ℕ) [Fact p.Prime] (r : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → O (JetTheory.Kb p) fun _ : ι => n) (w : Pt p ι (JetTheory.Kb p)) :
    ∀ (j : ℕ) (F : O (JetTheory.Kb p) fun _ : ι => n), F ∈ null p (JetTheory.Kb p) n k r τ γ U j →
      ev (JetTheory.Kb p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ newS p n k r τ γ U i, ev (JetTheory.Kb p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hne => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hne (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hne => by
    rw [null_succ_eq] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0 : ev (JetTheory.Kb p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (JetTheory.Kb p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hne (by rw [map_add, h, hb0, add_zero])
      obtain ⟨i, hi, G, hG, hG0⟩ := exists_newS_of_ev_ne p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0⟩

end chain

section constants
private theorem cC_nonneg (k s j : ℕ) : 0 ≤ cC k s j := by
  unfold cC qC eC
  split_ifs
  · exact le_rfl
  · positivity

theorem errorConst_nonneg (k : ℕ) : 0 ≤ eC k := by
  unfold eC; positivity

theorem theta_le_mu {k s : ℕ} (hθ : 0 < thC k s) (j : ℕ) : thC k s ≤ muC k s j := by
  unfold muC
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem theta_le_nu (k s j : ℕ) : thC k s ≤ nuC k s j := by
  unfold nuC
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => cC_nonneg k s i))
  unfold qC; positivity

theorem latticeBound_mono {k s i j : ℕ} (hij : i ≤ j) : rB k s i ≤ rB k s j := by
  unfold rB
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (cC_nonneg k s 1) (errorConst_nonneg k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * eC k) := div_nonneg (sq_nonneg _) (by have := errorConst_nonneg k; positivity)
  linarith

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem stageTowers_last (hs : 0 < s) : StageTowers (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [StageTowers, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | jf | jm | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := jm.1.isLt; simp only; omega)
  · trivial


theorem card_var_templateDepth_le (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (Var (templateDepth ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : Var (templateDepth ι κ φ n s) ≃ Σ l, Fin (templateDepth ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, templateDepth, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem finrank_degreeLT_pos {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : O (JetTheory.Kb p) dep) ∈ PolynomialsDegreeLT p dep (JetTheory.Kb p) N := by
    rw [mem_dLt]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [deg] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem mem_dLe_of_dLt {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : O K dep} (hR : R ∈ weightedDegreeLT p dep K 1 (θ * N)) :
    R ∈ weightedDegreeLE p dep K (towerIndicator T) (μ * N) ∧ R ∈ weightedDegreeLE p dep K 1 (μ * N) := by
  have hθμ : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_dLe]
    intro a ha
    have h1 : deg p (towerIndicator T) a ≤ deg p 1 a :=
      deg_mono (fun l => by unfold towerIndicator; split_ifs <;> simp) a
    linarith [(mem_dLt.1 hR) a ha]
  · rw [mem_dLe]
    intro a ha
    linarith [(mem_dLt.1 hR) a ha]
end count

end AbcNumberFields.BlockC
