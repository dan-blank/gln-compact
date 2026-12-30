import Mathlib
import ZilberPink.ModularCurvesEffective.Khovanskii.ModularCountLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.KhovanskiiModularChain

open Metric Set Module KhovanskiiArcs ChainPolynomialPullback ChainPolynomialAlgebra ChainPolynomialLift KhovanskiiBound

theorem hasKhovanskiiBound_union_inv {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : KhovanskiiChain X} {b : ℕ → ℕ} (hC : Smooth C) (h : HasKhovanskiiBound C b) (g : I → X → ℝ) (hg : ∀ i, Pol C 2 (g i))
    (h0 : ∀ i, ∀ x ∈ C.U, g i x ≠ 0) (T : Finset I) :
    Smooth ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ ∧
      HasKhovanskiiBound ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ (fun M => b (M + 5 * T.card)) := by
  classical
  have hS : ∀ T : Finset I, Smooth ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ := fun T =>
    ⟨hC.1, by
      rintro f (hf | ⟨i, -, rfl⟩)
      · exact hC.2 f hf
      · exact (pol_contDiffOn hC (hg i)).inv (h0 i)⟩
  refine ⟨hS T, ?_⟩
  induction T using Finset.induction_on with
  | empty => exact hasKhovanskiiBound_of_subset (C := C) rfl (by rintro f (hf | ⟨i, hi, -⟩); exacts [hf, by simp at hi]) h
  | insert a T ha ih =>
    have := hasKhovanskiiBound_loc (hS T) (pol_le (C := C) (C' := ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩)
      (fun _ hx => hx) (fun _ hf => Or.inl hf) (hg a)) ih
    refine hasKhovanskiiBound_mono (b := fun M => b (M + 2 + 3 + 5 * T.card))
      (fun M => le_of_eq (by rw [Finset.card_insert_of_notMem ha]; congr 1; ring)) (hasKhovanskiiBound_of_subset ?_ ?_ this)
    · ext x
      exact ⟨fun hx => ⟨hx, h0 a x hx⟩, fun hx => hx.1⟩
    · rintro f (hf | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hf)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

variable {ι : Type}

def DL (L : List (Fn ι)) : KhovanskiiChain (ι → ℝ) := ⟨univ, range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L}⟩

theorem one_W (L : List (Fn ι)) : (1 : Fn ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))

theorem W_mono (L : List (Fn ι)) {d e : ℕ} (h : d ≤ e) {f : Fn ι} (hf : f ∈ W L ^ d) : f ∈ W L ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ e _ ih => rw [pow_succ, ← mul_one f]; exact Submodule.mul_mem_mul ih (one_W L)

theorem W_of_pol {L : List (Fn ι)} {d : ℕ} {f : Fn ι} (h : Pol (DL L) d f) : f ∈ W L ^ d := by
  induction h with
  | const c => rw [pow_zero]; exact Submodule.mem_one.2 ⟨c, rfl⟩
  | gen hg =>
    rw [pow_one]
    exact Submodule.subset_span (hg.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul _ _ h1 h2 => rw [pow_add]; exact Submodule.mul_mem_mul h1 h2
  | mono hle _ h1 => exact W_mono L hle h1
  | congr he _ h1 => rwa [funext fun x => he x (mem_univ x)]

theorem pol_of_W {L : List (Fn ι)} (d : ℕ) : ∀ f ∈ W L ^ d, Pol (DL L) d f := by
  have h1 : ∀ f ∈ W L, Pol (DL L) 1 f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (rfl | hf) | hf
      exacts [.mono (by omega) (.const 1), .gen (Or.inl hf), .gen (Or.inr hf)]
    | zero => exact .mono (by omega) (.const 0)
    | add _ _ _ _ a b => exact .add a b
    | smul c _ _ a => exact chainPolynomial_const_mul a c
  induction d with
  | zero =>
    intro f hf
    rw [pow_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hf
    exact .const c
  | succ d ih =>
    intro f hf
    rw [pow_succ] at hf
    exact Submodule.mul_induction_on hf (fun m hm n hn => .mul (ih m hm) (h1 n hn)) fun _ _ a b => .add a b

theorem zOf_hc {ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : zOf e₁ e₂ x n ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ :=
  lt_trans (by norm_num) (abs_re_zT_lt_one_and_lt_im _ _).2

def IsGeneratorList {ν : Type} (e₁ e₂ : ν → ι) (L : List (Fn ι)) : Prop :=
  ∀ φ, φ ∈ L ↔ ∃ n, ∃ h ∈ RealGenerators, φ = fun x => h (zOf e₁ e₂ x n)

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem contDiff_zOf {ν : Type} (e₁ e₂ : ν → ι) (n : ν) (k : ℕ) : ContDiff ℝ k (fun x => zOf e₁ e₂ x n) :=
  (contDiff_zT k).comp (f := fun x : ι → ℝ => (x (e₁ n), x (e₂ n))) (by fun_prop)

omit [DecidableEq ι] in
theorem sm (j0 : J0) {ν : Type} {e₁ e₂ : ν → ι} {L : List (Fn ι)} (hL : IsGeneratorList e₁ e₂ L) {φ : Fn ι}
    (hφ : φ ∈ L) (k : ℕ) : ContDiff ℝ k φ := by
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  exact (contDiffOn_of_mem_realGenerators j0 hh k).comp_contDiff (contDiff_zOf e₁ e₂ n k) fun x => zOf_hc e₁ e₂ x n

theorem tw_eq (k x : ℕ) : KhovanskiiBound.tw k x = ModularCurvesEffective.exponentialTower k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ModularCurvesEffective.tw_succ, ← ih]; rfl

theorem cnt (j0 : J0) (hJ : KhovanskiiBoundEisenstein) {ν : Type} [Fintype ν] {e₁ e₂ : ν → ι} {L : List (Fn ι)}
    (he : Function.Injective (Sum.elim e₁ e₂)) (hL : IsGeneratorList e₁ e₂ L) {S : ℕ} (hS : 16 ≤ S)
    (hι : Fintype.card ι ≤ S) : Cnt (DL L) S (ModularCurvesEffective.exponentialTower 8 S) := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ν
  let κ := {i // ¬ i ∈ range (Sum.elim e₁ e₂)}
  have hc : Fintype.card ι = N * 2 + Fintype.card κ := by
    have a1 := Fintype.card_subtype_compl (fun i => i ∈ range (Sum.elim e₁ e₂))
    have a2 := Set.card_range_of_injective he
    have a3 := Fintype.card_subtype_le (fun i => i ∈ range (Sum.elim e₁ e₂))
    rw [Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin] at a2
    have a4 : Fintype.card {i // i ∈ range (Sum.elim e₁ e₂)} = N + N := by convert a2
    have a5 : Fintype.card κ = Fintype.card ι - (N + N) := by rw [← a4]; convert a1
    omega
  have hfr : finrank ℝ (Fin N → ℂ) = N * 2 := by rw [Module.finrank_pi_fintype]; simp
  have hgen : ∀ m, ∀ f ∈ HolomorphicGenerators, (fun z : Fin N → ℂ => (f (z m)).re) ∈ (JCh N).G ∧
      (fun z : Fin N → ℂ => (f (z m)).im) ∈ (JCh N).G := fun m f hf =>
    ⟨⟨m, f, mem_holomorphicGenerators.1 hf, Or.inl rfl⟩, ⟨m, f, mem_holomorphicGenerators.1 hf, Or.inr rfl⟩⟩
  have hJS : Smooth (JCh N) := by
    refine ⟨?_, ?_⟩
    · show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
          (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
    · rintro h ⟨i, f, hf, hh⟩
      have : ContDiffOn ℝ 1 (fun z : Fin N → ℂ => f (z i)) (JCh N).U :=
        (contDiffOn_of_mem_FL j0 (mem_holomorphicGenerators.2 hf) 1).comp (contDiff_apply ℝ ℂ i).contDiffOn
          fun z hz => lt_trans (by norm_num) (hz i).2
      rcases hh with rfl | rfl
      · exact Complex.reCLM.contDiff.comp_contDiffOn this
      · exact Complex.imCLM.contDiff.comp_contDiffOn this
  have jr : ∀ m, Pol (JCh N) 1 (fun z => (z m).re) := fun m => .gen (hgen m id (mem_holomorphicGenerators.2 (Or.inl rfl))).1
  have ji : ∀ m, Pol (JCh N) 1 (fun z => (z m).im - 3 / 4) := fun m =>
    .congr (fun z _ => sub_eq_add_neg _ _) (.add (.gen (hgen m id (mem_holomorphicGenerators.2 (Or.inl rfl))).2)
      (.mono (by omega) (.const (-(3 / 4)))))
  have c1 : Pol (JCh N) 2 (fun _ => (1 : ℝ)) := .mono (by omega) (.const 1)
  let g : Fin N × Fin 4 → (Fin N → ℂ) → ℝ := fun i z =>
    ![1 - (z i.1).re * (z i.1).re, (z i.1).im - 3 / 4, 1 + (z i.1).re * (z i.1).re,
      1 + ((z i.1).im - 3 / 4) * ((z i.1).im - 3 / 4)] i.2
  obtain ⟨hS2, hK2⟩ := hasKhovanskiiBound_union_inv hJS (hJ N) g (by
      rintro ⟨m, k⟩
      fin_cases k
      · exact .congr (fun z _ => by simp [g, sub_eq_add_neg]) (pol_lin c1 (.mul (jr m) (jr m)) (-1))
      · exact .mono (by omega) (ji m)
      · exact .add c1 (.mul (jr m) (jr m))
      · exact .add c1 (.mul (ji m) (ji m)))
    (by
      rintro ⟨m, k⟩ z hz
      have a1 := (sq_lt_one_iff_abs_lt_one _).2 (hz m).1
      have a2 := (hz m).2
      fin_cases k
      · show 1 - (z m).re * (z m).re ≠ 0; nlinarith
      · show (z m).im - 3 / 4 ≠ 0; linarith
      · show 1 + (z m).re * (z m).re ≠ 0; nlinarith [mul_self_nonneg (z m).re]
      · show 1 + ((z m).im - 3 / 4) * ((z m).im - 3 / 4) ≠ 0; nlinarith) Finset.univ
  set C2 : KhovanskiiChain (Fin N → ℂ) := ⟨(JCh N).U, (JCh N).G ∪ {f | ∃ i ∈ Finset.univ, f = fun x => (g i x)⁻¹}⟩
  have u2 : ∀ {d f}, Pol (JCh N) d f → Pol C2 d f := fun h =>
    pol_le (C := JCh N) (C' := C2) (fun _ hx => hx) (fun _ hf => Or.inl hf) h
  have gi : ∀ i, Pol C2 1 (fun z => (g i z)⁻¹) := fun i => .gen (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
  let φ : (ι → ℝ) → (Fin N → ℂ) × (κ → ℝ) := fun x => (fun m => zOf e₁ e₂ x (e.symm m), fun i => x i.1)
  have hm : ∀ x, φ x ∈ (C2.ext (κ → ℝ)).U := fun x => ⟨fun m => abs_re_zT_lt_one_and_lt_im _ _, mem_univ _⟩
  have hz : ∀ x n, (φ x).1 (e n) = zOf e₁ e₂ x n := fun x n => by simp [φ]
  have hco : ∀ i, ∃ f, Pol (C2.ext (κ → ℝ)) 2 f ∧ ∀ x, x i = f (φ x) := by
    intro i
    by_cases hi : i ∈ range (Sum.elim e₁ e₂)
    · obtain ⟨n | n, rfl⟩ := hi
      · refine ⟨_, pol_fst (.mul (u2 (jr (e n))) (gi (e n, 0))), fun x => ?_⟩
        show x (e₁ n) = ((φ x).1 (e n)).re * (1 - ((φ x).1 (e n)).re * ((φ x).1 (e n)).re)⁻¹
        rw [hz, zOf, zT_re_eq_xT]; exact (xT_sq_lt_one_and_inverse_and_hasDerivAt _).2.1
      · refine ⟨_, pol_fst (.mono (by omega) (pol_lin (u2 (ji (e n))) (gi (e n, 1)) (-1))), fun x => ?_⟩
        show x (e₂ n) = ((φ x).1 (e n)).im - 3 / 4 + (-1) * (((φ x).1 (e n)).im - 3 / 4)⁻¹
        rw [hz, zOf, zT_im_eq_add_yT, add_sub_cancel_left]; exact (yT_pos_and_inverse_and_hasDerivAt _).2.1
    · exact ⟨_, .mono (by omega) (.gen (Or.inr ⟨.proj ⟨i, hi⟩, rfl⟩)), fun _ => rfl⟩
  choose f hf hfx using hco
  have hφd : Differentiable ℝ φ :=
    (differentiable_pi.2 fun m => (contDiff_zOf e₁ e₂ _ 1).differentiable (by simp)).prodMk (by fun_prop)
  intro V _ _ _ F hF Z hZ
  refine (cnt_pull (C := C2.ext (κ → ℝ)) (D := DL L) φ 2 S _ (smooth_ext hS2) isOpen_univ
    (fun x _ => hm x) (fun x _ y _ h => funext fun i => by rw [hfx i x, hfx i y, h])
    (fun x _ => ⟨hφd x, ?_⟩) ?_ (hK2 (2 * S) (κ → ℝ) (by rw [hfr, finrank_fintype_fun_eq_card]; omega))
    V F hF Z hZ).trans ?_
  · have hinj : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]
      intro ζ hζ
      funext i
      have := (hasFDerivAt_apply (𝕜 := ℝ) i x).unique
        (((pol_differentiableAt (smooth_ext hS2) (hf i) (hm x)).hasFDerivAt.comp x
          (hφd x).hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall (hfx i)))
      have h2 := DFunLike.congr_fun this ζ
      rwa [ContinuousLinearMap.comp_apply, hζ, map_zero] at h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ φ x).toLinearMap) (by
        rw [finrank_prod, hfr, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, hc])).1 hinj⟩
  · rintro g (⟨i, rfl⟩ | hg)
    · exact ⟨f i, hf i, fun x _ => hfx i x⟩
    · obtain ⟨n, h, hh, rfl⟩ := (hL g).1 hg
      refine ⟨fun p => h (p.1 (e n)), pol_fst (f := fun z : Fin N → ℂ => h (z (e n))) (.mono one_le_two ?_),
        fun x _ => by simp only [hz]⟩
      rcases mem_GL.1 hh with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      exacts [gi (e n, 2), gi (e n, 3), u2 (.gen (hgen _ q hq).1), u2 (.gen (hgen _ q hq).2)]
  · show ModularCurvesEffective.exponentialTower 6 _ ≤ _
    rw [show ModularCurvesEffective.exponentialTower 8 S = ModularCurvesEffective.exponentialTower 6 (ModularCurvesEffective.exponentialTower 1 (ModularCurvesEffective.exponentialTower 1 S)) by rw [tw_tw, tw_tw]]
    have hB : Big (ModularCurvesEffective.exponentialTower 1 S) := by
      show 2 ^ 16 ≤ 2 ^ S
      exact Nat.pow_le_pow_right (by norm_num) hS
    refine tw_mono 6 (up (k := 0) (c := 2) hB (by norm_num) ?_)
    have a1 : S ≤ ModularCurvesEffective.exponentialTower 1 S := le_tw 1 S
    have a2 : 65536 ≤ ModularCurvesEffective.exponentialTower 1 S := hB
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, tw_zero]
    nlinarith

end ModularCurvesEffective.K.KhovanskiiModularChain
