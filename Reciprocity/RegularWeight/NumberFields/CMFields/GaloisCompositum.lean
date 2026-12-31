import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedGaloisPoint
import Reciprocity.RegularWeight.LocalFields.Units.PrincipalUnits
import Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
section

open scoped Pointwise
open CharactersWithLocalConditions

set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.FiniteGaloisCompositum

theorem gal_le {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem fin_quot (N : Fld) [FiniteDimensional ℚ N] : Finite (G ⧸ Gal N) :=
  Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen N)

theorem gal_fin (A B : Fld) (hA : FiniteDimensional ℚ A) (hB : FiniteDimensional ℚ B) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ (∀ σ g : G, g ∈ Gal N → σ * g * σ⁻¹ ∈ Gal N) ∧
      Gal N ≤ Gal A ∧ Gal N ≤ Gal B := by
  obtain ⟨N, h1, h2, h3, h4⟩ := DworkFamily.M.MonodromyResidueSums.gal_closure A B hA hB
  exact ⟨N, h1, fun σ g hg => h2.2 σ (DworkFamily.M.MonodromyResidueSums.mem_gal_bot σ) g hg, gal_le h3, gal_le h4⟩

theorem conj_dec {P : Ideal Zb} {g : G} (hg : g ∈ Dec P) (γ : G) : γ * g * γ⁻¹ ∈ Dec (γ • P) := by
  have hg' : g • P = P := hg
  show (γ * g * γ⁻¹) • (γ • P) = γ • P
  rw [mul_smul, mul_smul, inv_smul_smul, hg']

theorem max_l (l : ℕ) [hl : Fact l.Prime] : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P :=
  ModularityOverCMFields.PotentialModularityOverBase.max_over hl.out

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (σ : G) : (σ • P).IsMaximal := by
  have := hP
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem natCast_mem_smul₂ {P : Ideal Zb} {n : ℕ} (h : (n : Zb) ∈ P) (σ : G) : (n : Zb) ∈ σ • P := by
  have e : σ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb σ) n
  have := Ideal.smul_mem_pointwise_smul σ _ P h
  rwa [e] at this

theorem natCast_mem_of_mem_smul {P : Ideal Zb} {n : ℕ} {σ : G} (h : (n : Zb) ∈ σ • P) : (n : Zb) ∈ P := by
  have e : σ⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb σ⁻¹) n
  have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 h
  rwa [e] at this

end FramedDeformation.FiniteGaloisCompositum
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.GenericElementStatements₂

def GenericInitialElementExists : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E), ∃ g : G, I.IsGenericForSeed g ∧ ∀ σ : G, σ * g * σ⁻¹ ∈ Gal L ⊓ Gal I.K0

def GenericStepElementExists : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E), ∃ g : G, I.IsGenericForStepPoints g ∧ ∀ σ : G, σ * g * σ⁻¹ ∈ Gal L ⊓ Gal I.K0

theorem norm_l_lt (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  have h1 : ((l : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [h1, norm_algebraMap']; exact Padic.norm_p_lt_one

theorem ev_lt (l : ℕ) [Fact l.Prime] {r : ℝ} (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, ‖(l : Ql l)‖ ^ (n + 1) < r := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (l : Ql l)) (norm_l_lt l)
  have t' := t.comp (tendsto_add_atTop_nat 1)
  exact t'.eventually (gt_mem_nhds hr)

theorem ev_fix (l : ℕ) [Fact l.Prime] (K : ℕ) (g : G) (hg : ∀ i : ℕ, 0 < i → AutomorphyLiftingStatement.eps l g ^ i ≠ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k, 0 < k → k ≤ K → ‖(l : Ql l)‖ ^ (n + 1) < ‖AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1‖ := by
  have h : ∀ k ∈ Finset.range (K + 1), ∀ᶠ n : ℕ in atTop,
      0 < k → ‖(l : Ql l)‖ ^ (n + 1) < ‖AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1‖ := by
    intro k _
    by_cases hk : 0 < k
    · have hne : AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1 ≠ 0 := sub_ne_zero.2 (hg _ (by omega))
      exact (ev_lt l (norm_pos_iff.2 hne)).mono fun n hn _ => hn
    · exact Eventually.of_forall fun n h => absurd h hk
  have := (Finset.eventually_all _).2 h
  exact this.mono fun n hn k hk hkK => hn k (Finset.mem_range.2 (by omega)) hk

def PreC : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E), ∃ cP L₁ gd gs, I.Pre cP L₁ gd gs

theorem assemble (hs : GenericInitialElementExists) (hd : GenericStepElementExists) : PreC := by
  intro L _ _ n₀ mC l _ ι E I
  obtain ⟨gd, hgd, cd⟩ := hd L n₀ mC l ι E I
  obtain ⟨gs, hgs, cs⟩ := hs L n₀ mC l ι E I
  have ev := ((ev_fix l ((4 * (n₀ * mC)) ^ 2 + 2) gd hgd.1).and (ev_fix l ((4 * (n₀ * mC)) ^ 2 + 2) gs hgs.1)).and
    (eventually_ge_atTop I.ds.choose)
  obtain ⟨cP, ⟨h1, h2⟩, h3⟩ := ev.exists
  obtain ⟨L₁, hL₁⟩ := (I.ds.choose_spec cP h3).1
  refine ⟨cP, L₁, gd, gs, hgd, hgs, h3, hL₁, ?_⟩
  intro g hg
  rcases hg with rfl | hg
  · exact ⟨cd, h1⟩
  · rw [Set.mem_singleton_iff] at hg; subst hg; exact ⟨cs, h2⟩

end ChangeOfWeight.GenericElementStatements₂
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.GenericStepElement

theorem genericStepElementExists_holds₂ : ChangeOfWeight.GenericElementStatements₂.GenericStepElementExists := by
  intro L _ _ n₀ mC l _ ι E I
  have hfM := I.top.fdM
  obtain ⟨N, hfd, hnorm, hNM, hNK⟩ := FramedDeformation.FiniteGaloisCompositum.gal_fin (I.M ⊔ L) I.K0
    (IntermediateField.finiteDimensional_sup _ _) I.fdK0
  have hNF : Gal N ≤ Gal I.D.F := fun x hx => I.top.MF x (FramedDeformation.FiniteGaloisCompositum.gal_le le_sup_left (hNM hx))
  have hNL : Gal N ≤ Gal I.D.L := FramedDeformation.FiniteGaloisCompositum.gal_le (I.top.LM.trans le_sup_left) |>.trans' hNM
  have hNL' : Gal N ≤ Gal L := FramedDeformation.FiniteGaloisCompositum.gal_le le_sup_right |>.trans' hNM
  obtain ⟨c', W, fW, Pw, jw, H, C, S, cw, hcwF, hcwL, -, huniq, -, -, -, -, gen⟩ := I.top.steps
  obtain ⟨P₀, hmax, hl⟩ := FramedDeformation.FiniteGaloisCompositum.max_l l
  have := hfd
  have := FramedDeformation.FiniteGaloisCompositum.fin_quot N
  let T := {p : W × (G ⧸ Gal N) // ∃ x : G, (x : G ⧸ Gal N) = p.2 ∧
    x • P₀ = (if (Pw p.1).2 then (Pw p.1).1.1 else cw • (Pw p.1).1.1)}
  have : Fintype T := Fintype.ofFinite T
  obtain ⟨g, hgDN, heps, hlam⟩ := gen T (fun t => t.1.1) (fun t => Classical.choose t.2) P₀ N hfd hmax hl
    (fun t => (Classical.choose_spec t.2).2.symm)
  have key : ∀ σ : G, ∃ (t : T) (τ : G), τ ∈ Gal I.D.F ∧ (τ ∈ Gal I.D.L ↔ (Pw t.1.1).2 = true) ∧
      τ * (σ * g * σ⁻¹) * τ⁻¹ = (if (Pw t.1.1).2 then Classical.choose t.2 * g * (Classical.choose t.2)⁻¹
        else cw⁻¹ * (Classical.choose t.2 * g * (Classical.choose t.2)⁻¹) * cw) := by
    intro σ
    have hm : (σ • P₀).IsMaximal := FramedDeformation.FiniteGaloisCompositum.max_smul hmax σ
    have hlσ : (l : Zb) ∈ σ • P₀ := FramedDeformation.FiniteGaloisCompositum.natCast_mem_smul₂ hl σ
    have hno : ¬ PolarisedDeformation.GreenbergWilesCohomology.Out I.D.F I.D.T (σ • P₀) := fun ho => I.top.ok.ell _ hm ho hlσ
    unfold PolarisedDeformation.GreenbergWilesCohomology.Out at hno
    push Not at hno
    obtain ⟨P', hP'T, h, hhF, hh⟩ := hno
    have hlP' : (l : Zb) ∈ P' := FramedDeformation.FiniteGaloisCompositum.natCast_mem_of_mem_smul (σ := h) (hh ▸ hlσ)
    by_cases hhL : h ∈ Gal I.D.L
    · obtain ⟨w, hw, -⟩ := huniq ⟨P', hP'T⟩ true hlP'
      have hx : (h⁻¹ * σ) • P₀ = (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1) := by
        rw [hw, mul_smul, hh]; simp
      let t : T := ⟨(w, ((h⁻¹ * σ : G) : G ⧸ Gal N)), h⁻¹ * σ, rfl, hx⟩
      have hy := Classical.choose_spec t.2
      have hn : (h⁻¹ * σ)⁻¹ * Classical.choose t.2 ∈ Gal N := QuotientGroup.eq.1 hy.1.symm
      have e1 : Classical.choose t.2 * σ⁻¹ = h⁻¹ * (σ * ((h⁻¹ * σ)⁻¹ * Classical.choose t.2) * σ⁻¹) := by group
      have hs : (Pw t.1.1).2 = true := by simp [t, hw]
      refine ⟨t, Classical.choose t.2 * σ⁻¹, ?_, ?_, ?_⟩
      · rw [e1]; exact mul_mem (inv_mem hhF) (hNF (hnorm σ _ hn))
      · rw [e1]; exact ⟨fun _ => hs, fun _ => mul_mem (inv_mem hhL) (hNL (hnorm σ _ hn))⟩
      · rw [if_pos (α := G) hs]; group
    · obtain ⟨w, hw, -⟩ := huniq ⟨P', hP'T⟩ false hlP'
      have hx : (cw * h⁻¹ * σ) • P₀ = (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1) := by
        rw [hw, mul_smul, mul_smul, hh]; simp
      let t : T := ⟨(w, ((cw * h⁻¹ * σ : G) : G ⧸ Gal N)), cw * h⁻¹ * σ, rfl, hx⟩
      have hy := Classical.choose_spec t.2
      have hn : (cw * h⁻¹ * σ)⁻¹ * Classical.choose t.2 ∈ Gal N := QuotientGroup.eq.1 hy.1.symm
      have e1 : cw⁻¹ * Classical.choose t.2 * σ⁻¹ =
          h⁻¹ * (σ * ((cw * h⁻¹ * σ)⁻¹ * Classical.choose t.2) * σ⁻¹) := by group
      have hs : (Pw t.1.1).2 = false := by simp [t, hw]
      refine ⟨t, cw⁻¹ * Classical.choose t.2 * σ⁻¹, ?_, ?_, ?_⟩
      · rw [e1]; exact mul_mem (inv_mem hhF) (hNF (hnorm σ _ hn))
      · rw [e1]
        refine ⟨fun hτ => absurd ?_ hhL, fun h' => absurd (hs.symm.trans h') (by decide)⟩
        have k2 : ∀ x y : G, x = y * (x⁻¹ * y)⁻¹ := fun x y => by group
        have := mul_mem (hNL (hnorm σ _ hn)) (inv_mem hτ)
        rwa [← k2] at this
      · rw [if_neg (α := G) (by simp [hs])]; group
  choose tf τf hτF hτL heq using key
  refine ⟨g, ⟨heps, fun k σ a => Classical.choose (hlam (tf σ) k) a, ?_, ?_⟩, ?_⟩
  · intro k σ
    have sp := Classical.choose_spec (hlam (tf σ) k)
    have hγ := (Classical.choose_spec (tf σ).2).2
    have hgD := (Subgroup.mem_inf.1 hgDN).1
    have hgN := (Subgroup.mem_inf.1 hgDN).2
    refine ⟨(Pw (tf σ).1.1).1, τf σ, hτF σ, ?_, ?_⟩
    · rw [heq σ]
      show _ ∈ Dec _ ⊓ Gal _
      by_cases hs : (Pw (tf σ).1.1).2 = true
      · rw [if_pos (α := G) hs]
        have hγ' : Classical.choose (tf σ).2 • P₀ = (Pw (tf σ).1.1).1.1 := hγ.trans (if_pos hs)
        refine Subgroup.mem_inf.2 ⟨?_, hNF (hnorm _ g hgN)⟩
        have := FramedDeformation.FiniteGaloisCompositum.conj_dec hgD (Classical.choose (tf σ).2)
        rw [hγ'] at this
        exact this
      · rw [if_neg (α := G) hs]
        have hγ' : Classical.choose (tf σ).2 • P₀ = cw • (Pw (tf σ).1.1).1.1 := hγ.trans (if_neg hs)
        refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
        · have := FramedDeformation.FiniteGaloisCompositum.conj_dec (FramedDeformation.FiniteGaloisCompositum.conj_dec hgD (Classical.choose (tf σ).2)) cw⁻¹
          rw [inv_inv, hγ', inv_smul_smul] at this
          exact this
        · have := hnorm cw⁻¹ _ (hnorm (Classical.choose (tf σ).2) g hgN)
          rw [inv_inv] at this
          exact hNF this
    · by_cases hs : (Pw (tf σ).1.1).2 = true
      · rw [if_pos ((hτL σ).2 hs), (heq σ).trans (if_pos (α := G) hs)]
        refine Eq.trans ?_ sp.1
        simp only [hs, ↓reduceIte]
        try rfl
      · rw [if_neg (fun h' => hs ((hτL σ).1 h')), (heq σ).trans (if_neg (α := G) hs)]
        refine Eq.trans ?_ sp.1
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        try rfl
  · intro k σ σ' a a'
    have sp := Classical.choose_spec (hlam (tf σ) k)
    have sp' := Classical.choose_spec (hlam (tf σ') k)
    refine ⟨?_, fun e he hne => sp.2.1 a a' e he hne, ?_⟩
    · intro h0
      have h1 : |(1 : ℤ)| ≤ 2 * ((n₀ * mC : ℕ) : ℤ) + 2 := by
        rw [abs_one]; have := Int.natCast_nonneg (n₀ * mC); linarith
      apply sp.2.1 a a 1 (by exact_mod_cast h1) (Or.inr one_ne_zero)
      simp only at h0 ⊢
      rw [h0]; simp
    · have hr : (∏ b, (Polynomial.X - Polynomial.C (Classical.choose (hlam (tf σ') k) b))).IsRoot
          (Classical.choose (hlam (tf σ') k) a') := by
        simp only [Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ a') (sub_self _)
      rw [← sp'.1] at hr
      exact sp.2.2 a (tf σ') _ hr
  · intro σ
    have := hnorm σ g (Subgroup.mem_inf.1 hgDN).2
    exact Subgroup.mem_inf.2 ⟨hNL' this, hNK this⟩

end FramedDeformation.GenericStepElement
end
end
section

theorem ChangeOfWeight.GenericElementStatements₂.genericStepElementExists_holds : ChangeOfWeight.GenericElementStatements₂.GenericStepElementExists := FramedDeformation.GenericStepElement.genericStepElementExists_holds₂

end
