module

public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.Clipping
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.LabelCurve
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.MarkovInequality
import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.Projections
import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.Construction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Step

theorem Most.choice' {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → PrimeWindow₂ C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : Most ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ Most (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (PrimeWindow₂ C₀ J)
  set good : Finset (PrimeWindow₂ C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine Scale.card_filter_lt_le _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have markov : Most ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine of_finset _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact PrimeWindow₂.card_le good
  exact (markov.and hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
omit hA h₀ in
set_option linter.unusedVariables false in
theorem potential {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.mean = 0) (hG : G.mean = 0) (hyX : dist y (prZ B.X y) ≤ κ)
    (hGY : dist G (prZ B.Y G) ≤ ε) (off : ∃ I, LivesOn I G ∧ nm q B.lX ∉ I) (hz : dist z₀ (y ⊞₂ ϱ • G) ≤ κ)
    (pos : ip z₀ (prZ B.Y G) ≤ ip u (prZ B.Y G)) (hu : |u.mean| ≤ κ) (hκ : κ ≤ 1) (hm : nrm y + ϱ * nrm G + 1 ≤ m) :
    nrm (prZ B.X u) ^ 2 ≤ nrm y ^ 2 - (nrm z₀ ^ 2 - nrm u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (unif_pair_iff.1 (B.unif hq hq')).2.2
  have κ₀ : 0 ≤ κ := dist_nonneg.trans hz
  have ϱ₀ : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨cX, clX⟩ := cone_fix (X := A.M.F) B.X
  obtain ⟨cY, clY⟩ := cone_fix (X := A.M.F) B.Y
  have orth : ∀ x : A.M.F, ip x (prZ B.X y) = 0 → |ip x y| ≤ nrm x * κ := fun x hx => by
    simpa [hx] using (abs_coneInner_sub_le x y (prZ B.X y)).trans (mul_le_mul_of_nonneg_left hyX (nrm_nonneg x))
  have hyG : |ip G y| ≤ nrm G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact orth G (inner_eq_zero_of_inN_of_livesOn (Finset.disjoint_singleton_right.2 hX) (inInvariantPolarCone_of_mean_eq_zero₂ hG) hI
      (livesOn_proj (dependsOn_coord q B.lX) y))
  have hyG' := orth _ (N_var indep.symm (inInvariantPolarCone_of_mean_eq_zero₂ (mean_proj_eq_zero B.Y hG)) (fix_proj₂ _ _) (fix_proj₂ _ _))
  have pyth : nrm (prZ B.Y G) ^ 2 = nrm G ^ 2 - dist G (prZ B.Y G) ^ 2 := nrm_proj_sq cY clY G
  have short : nrm (prZ B.Y G) ≤ nrm G := nrm_proj_le cY clY G
  have low : ϱ * nrm (prZ B.Y G) ^ 2 - 2 * κ * nrm (prZ B.Y G) ≤ ip u (prZ B.Y G) := by
    have self : ip G (prZ B.Y G) = nrm (prZ B.Y G) ^ 2 := (proj_cone cY clY G).2.1
    have box := coneInner_box_superadditive (prZ B.Y G) y (ϱ • G)
    have lip := (product_sub_product_le (prZ B.Y G) (y ⊞₂ ϱ • G) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (nrm_nonneg _))
    rw [coneInner_smul_right, coneInner_comm _ G, self] at box
    rw [coneInner_comm _ z₀] at lip
    linarith [(abs_le.1 hyG').1]
  have projY : _ ≤ nrm (prZ B.Y u) ^ 2 := sq_le_nrm_proj cY clY (fix_proj₂ B.Y G) ϱ₀ (by positivity) low
  have split : nrm (prZ B.X u) ^ 2 + nrm (prZ B.Y u) ^ 2 ≤ nrm u ^ 2 + nrm (pr0 u) ^ 2 :=
    two isCone_isRenamingInvariant.1 isCone_isRenamingInvariant.2 cX clX cY clY (fun x hx => by
      rw [show Hadamard.proj _ x = pr0 x from proj_eq_projInvariant_of_indep indep hx]
      exact (proj_cone isCone_isRenamingInvariant.1 isCone_isRenamingInvariant.2 x).1) u
  have inv : nrm (pr0 u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) ((norm_projInvariant_le_abs_mean u).trans hu) 2
  have boxsq := nrm_box_sq y (ϱ • G)
  have boxle := nrm_box_le y (ϱ • G)
  rw [nrm_smul] at boxsq boxle
  rw [coneInner_smul_right, coneInner_comm y] at boxsq
  have up : nrm z₀ ^ 2 ≤ (nrm (y ⊞₂ ϱ • G) + κ) ^ 2 :=
    pow_le_pow_left₀ (nrm_nonneg _) ((nrm_le_add_dist _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (prZ B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg hGY 2
  have y₀ := nrm_nonneg y
  have G₀ : 0 ≤ ϱ * nrm G := mul_nonneg ϱ₀ (nrm_nonneg G)
  have e₁ : κ * (ϱ * nrm (prZ B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * nrm (y ⊞₂ ϱ • G) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * ip G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hyG).2 ϱ₀
    have : κ * (ϱ * nrm G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [pyth] at projY
  linarith
end AbcFoundations.JetTheory
