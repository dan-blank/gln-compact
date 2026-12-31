import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
section
open NumberField IsDedekindDomain Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

abbrev PB (F : Type) [Field F] [NumberField F] (S0 : Finset (Pl F)) (n : ℕ) (B : ℝ) : Type :=
  {p : SAdicSymplecticGroup F S0 n × ℝ // (∀ v i j, ‖(p.1.2 v).val i j‖ ≤ B) ∧ 0 < p.2}

theorem cont_re (w : InfinitePlace F) : Continuous fun g : SAdicSymplecticGroup F S0 n => (g.1 w).val :=
  continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)
def par (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
    (B : ℝ) : CellEstimates.Params F n (PB F S0 n B) where
  g p := archimedeanComponent₂ p.1.1
  u p := p.1.2
  g_cont := continuous_pi fun _ => (cont_re _).comp (continuous_fst.comp continuous_subtype_val)
  g_unit p _ := (SymplecticGroup.symplectic_det (p.1.1.1 _).2).ne_zero
  u_cont := continuous_snd.comp continuous_subtype_val
  u_pos p := p.2.2

theorem gnorm_ginf_eq_ht (g : SAdicSymplecticGroup F S0 n) : CellEstimates.gnorm (archimedeanComponent₂ g) = ht g := by
  rw [ht, CellEstimates.gnorm, ← (plE F).iSup_comp]
  refine iSup_congr fun w => ?_
  rw [placeEquiv_apply_eq_realEmbedding, ginf_re_eq_val, SymplecticGroup.coe_inv']
  rfl

open Classical in
def toGL (m : Matrix (Fin n) (Fin n) F) : GL (Fin n) F := if h : IsUnit m then h.unit else 1
def totalWhittakerProduct (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ)
    (gL : Mat n F) (T : ℕ) (a : GL (Fin n) F) (g : SAdicSymplecticGroup F S0 n) : ℂ :=
  (∏ w, wre w ((siegelLeviBlockMatrix a * gL).map (re w) * scalarLeviMatrix n ℝ T * (g.1 w).val)) *
  (∏ v, wS v ((siegelLeviBlockMatrix a * gL).map (toV v.1) * scalarLeviMatrix n _ T * (g.2 v).val))

open Classical in
def ser (𝓕 : Frames F S0 n) (Rep : (Fin n → F) → Set (GL (Fin n) F))
    (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ)
    (W : 𝓕.Lag → ℝ → GL (Fin n) F → ℂ) (γ : ℝ → ℂ) (B : ℝ) :
    CellEstimates.Series F n 𝓕.Lag (PB F S0 n B) where
  reps := {m | ∃ y, ∃ a ∈ Rep y, a.val = m}
  w L T m p := if IsPrimeToPlaces S0 T then totalWhittakerProduct wre wS (𝓕.g L) T (toGL m) p.1.1 else 0
  W L t m := W L t (toGL m)
  Γ := γ

end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

def toL (x : Rn F S0 n) : CellEstimates.Rn S0 n := (fun i σ => x.1 ((plE F).symm σ) i, fun i v => x.2 v i)
def ofL (x : CellEstimates.Rn S0 n) : Rn F S0 n := (fun w i => x.1 i (re w), fun v i => x.2 i v)
theorem continuous_toSAdicVectors : Continuous (toL : Rn F S0 n → CellEstimates.Rn S0 n) := by unfold toL; fun_prop
theorem continuous_ofSAdicVectors : Continuous (ofL : CellEstimates.Rn S0 n → Rn F S0 n) := by unfold ofL; fun_prop
theorem ofSAdicVectors_toSAdicVectors (x : Rn F S0 n) : ofL (toL x) = x := by simp [ofL, toL, symm_re]
theorem toSAdicVectors_emb (r : Fin n → F) : toL (emb S0 r) = CellEstimates.emb S0 r := by
  simp [toL, emb, CellEstimates.emb, re_symm, toCompletion_eq_finitePlace_embedding]
theorem norm_toSAdicVectors_fst_le (x : Rn F S0 n) : ‖(toL x).1‖ ≤ ‖x.1‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun σ =>
      (norm_le_pi_norm (x.1 ((plE F).symm σ)) i).trans (norm_le_pi_norm x.1 _)
theorem norm_toSAdicVectors_fst (x : Rn F S0 n) : ‖(toL x).1‖ = ‖x.1‖ :=
  (norm_toSAdicVectors_fst_le x).antisymm <| (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      have := (norm_le_pi_norm ((toL x).1 i) (re w)).trans (norm_le_pi_norm (toL x).1 i)
      simpa [toL, symm_re] using this
theorem dense_emb (h : DenseRange (CellEstimates.emb S0 (n := n))) :
    DenseRange (emb S0 : (Fin n → F) → Rn F S0 n) := by
  have := (Function.RightInverse.surjective (ofSAdicVectors_toSAdicVectors (S0 := S0) (n := n))).denseRange.comp h continuous_ofSAdicVectors
  convert this using 1
  funext r
  rw [Function.comp, ← toSAdicVectors_emb, ofSAdicVectors_toSAdicVectors]

def szS (g : GS F S0 n) : ℝ := ∑ v, ∑ i, ∑ j, ‖(g v).val i j‖
theorem continuous_sAdicSize : Continuous (szS : GS F S0 n → ℝ) := by
  unfold szS
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => Continuous.norm ?_
  have h : Continuous fun g : GS F S0 n => (g v).val := continuous_subtype_val.comp (continuous_apply v)
  exact h.matrix_elem i j
theorem norm_entry_le_sAdicSize (g : GS F S0 n) (v i j) : ‖(g v).val i j‖ ≤ szS g :=
  (Finset.single_le_sum (f := fun j => ‖(g v).val i j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans <|
  (Finset.single_le_sum (f := fun i => ∑ j, ‖(g v).val i j‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans <|
  Finset.single_le_sum (f := fun v => ∑ i, ∑ j, ‖(g v).val i j‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.mem_univ v)

theorem glue (c : (Fin n → F) → SAdicSymplecticGroup F S0 n → ℝ → ℂ) (M : ℝ)
    (h : ∀ B : ℝ, CellEstimates.Prop46 S0 n (par F S0 n B).parameterSizeBound (fun r p => c r p.1.1 p.1.2) M) :
    DenseRange (emb S0 : (Fin n → F) → Rn F S0 n) ∧ PoincareCoefficientExtension c M := by
  classical
  have hd := (h 0).1
  choose Cx hc he hb using fun B => (h B).2
  have uniq : ∀ B B' x (p : PB F S0 n B) (p' : PB F S0 n B'), p.1 = p'.1 →
      Cx B x p = Cx B' x p' := fun B B' x p p' e => by
    have := hd.equalizer (g := fun x => Cx B x p) (h := fun x => Cx B' x p')
      ((hc B).comp (Continuous.prodMk_left p)) ((hc B').comp (Continuous.prodMk_left p'))
      (funext fun r => by simp only [Function.comp, he, e])
    exact congrFun this x
  refine ⟨dense_emb hd, fun x g u => if hu : 0 < u then
    Cx (szS g.2) (toL x) ⟨(g, u), norm_entry_le_sAdicSize g.2, hu⟩ else 0, ?_, ?_, ?_⟩
  · intro p₀ hp₀
    have hs : {p : Rn F S0 n × SAdicSymplecticGroup F S0 n × ℝ | szS p.2.1.2 < szS p₀.2.1.2 + 1} ∈ nhds p₀ :=
      (continuous_sAdicSize.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).continuousAt.eventually
        (gt_mem_nhds (by simp))
    rw [← continuousWithinAt_inter hs]
    have hp₁ : szS p₀.2.1.2 < szS p₀.2.1.2 + 1 := by simp
    generalize szS p₀.2.1.2 + 1 = B at hp₁
    refine ContinuousOn.continuousWithinAt ?_ ⟨hp₀, hp₁⟩
    rw [continuousOn_iff_continuous_domRestrict]
    let f : ({p : Rn F S0 n × SAdicSymplecticGroup F S0 n × ℝ | 0 < p.2.2} ∩ {p | szS p.2.1.2 < B} : Set _) →
        CellEstimates.Rn S0 n × PB F S0 n B := fun p =>
      (toL p.1.1, ⟨p.1.2, fun v i j => (norm_entry_le_sAdicSize _ v i j).trans p.2.2.le, p.2.1⟩)
    have hf : Continuous f := (continuous_toSAdicVectors.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    convert (hc B).comp hf using 1
    funext p
    exact (dif_pos p.2.1).trans (uniq _ _ _ _ _ rfl)
  · intro r g u hu
    simp only [dif_pos hu, toSAdicVectors_emb, he]
  · intro 𝒦 h𝒦
    obtain ⟨B, hB⟩ := (h𝒦.image continuous_sAdicSize).bddAbove
    obtain ⟨C, hC⟩ := hb B
    refine ⟨C, fun x g u hg hu => ?_⟩
    have := hC (toL x) ⟨(g, u), fun v i j => (norm_entry_le_sAdicSize _ v i j).trans (hB ⟨_, hg, rfl⟩), hu⟩
    simp only [dif_pos hu]
    rw [uniq B (szS g.2) _ _ ⟨(g, u), norm_entry_le_sAdicSize g.2, hu⟩ rfl] at this
    simpa only [CellEstimates.Params.parameterSizeBound, par, gnorm_ginf_eq_ht, norm_toSAdicVectors_fst, add_assoc] using this
end AdelicSymplecticBasics
end
end
