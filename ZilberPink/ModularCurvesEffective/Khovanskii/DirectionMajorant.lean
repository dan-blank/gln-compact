import Mathlib
import ZilberPink.ModularCurvesEffective.Khovanskii.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.KhovanskiiArcs

open Metric Set Module

theorem pol_le {X : Type} {C C' : KhovanskiiChain X} (hU : C'.U ⊆ C.U) (hG : C.G ⊆ C'.G) {d : ℕ} {f : X → ℝ}
    (h : Pol C d f) : Pol C' d f := by
  induction h with
  | const c => exact .const c
  | gen hg => exact .gen (hG hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | mono hle _ h1 => exact .mono hle h1
  | congr he _ h1 => exact .congr (fun x hx => he x (hU hx)) h1

theorem pol_loc {X : Type} {C : KhovanskiiChain X} (g : X → ℝ) {d : ℕ} {f : X → ℝ} (h : Pol C d f) :
    Pol (C.loc g) d f := pol_le (C := C) (C' := C.loc g) (fun _ hx => hx.1) (subset_insert _ _) h

theorem pol_lin {X : Type} {C : KhovanskiiChain X} {d : ℕ} {f g : X → ℝ} (hf : Pol C d f) (hg : Pol C d g)
    (c : ℝ) : Pol C d (fun x => f x + c * g x) :=
  .add hf (.mono (by omega) (.mul (.const c) hg))

theorem pol_prod {X : Type} {C : KhovanskiiChain X} {d k : ℕ} {f : Fin k → X → ℝ} (h : ∀ i, Pol C d (f i)) :
    Pol C (k * d) (fun x => ∏ i, f i x) := by
  induction k with
  | zero => exact .congr (fun x _ => by simp) (.mono (Nat.zero_le _) (.const 1))
  | succ k ih =>
    exact .congr (fun x _ => by rw [Fin.prod_univ_succ])
      (.mono (by rw [Nat.succ_mul]; omega) (.mul (h 0) (ih fun i => h i.succ)))

theorem polV_mono {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : KhovanskiiChain X} {d e : ℕ}
    {F : X → V} (h : IsChainPolynomialMap C d F) (hde : d ≤ e) : IsChainPolynomialMap C e F := fun l => .mono hde (h l)

theorem isChainPolynomialMap_prod {X V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {C : KhovanskiiChain X} {d : ℕ} {F : X → V} {F' : X → V'} (h : IsChainPolynomialMap C d F)
    (h' : IsChainPolynomialMap C d F') : IsChainPolynomialMap C d (fun x => (F x, F' x)) := by
  intro l
  refine .congr (fun x _ => ?_) (.add (h (l.comp (ContinuousLinearMap.inl ℝ V V')))
    (h' (l.comp (ContinuousLinearMap.inr ℝ V V'))))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

section
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem sep (h4 : K4a) {U : Set X} {H : X → V} (hH : IsLocalDiffeomorphismOn U H) {d : V} {τ τ' ε : ℝ} {σ σ' : ℝ → X}
    (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ') (hσ : Lift U H 0 d 0 τ σ) (hσ' : Lift U H 0 d 0 τ' σ') (s : V → X)
    (hs : ContinuousOn s (ball (H (σ τ)) ε)) (hs0 : s (H (σ τ)) = σ τ)
    (hs1 : ∀ v ∈ ball (H (σ τ)) ε, s v ∈ U ∧ H (s v) = v) (hb : H (σ' τ') ∈ ball (H (σ τ)) ε)
    (he : σ' τ' = s (H (σ' τ'))) : σ 0 = σ' 0 := by
  have hu := (h4 X V U H hH).1
  have e1 : H (σ τ) = τ • d := by simpa using (hσ.2 τ ⟨hτ, le_rfl⟩).2
  have e2 : H (σ' τ') = τ' • d := by simpa using (hσ'.2 τ' ⟨hτ', le_rfl⟩).2
  rw [e1] at hs hs0 hs1 hb
  rw [e2] at hb he
  have hball : ∀ x : ℝ, |x - τ| ≤ |τ' - τ| → x • d ∈ ball (τ • d) ε := by
    intro x hx
    rw [mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs] at hb ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) hb
  have hcs : ∀ a b : ℝ, (∀ x ∈ Icc a b, |x - τ| ≤ |τ' - τ|) →
      ContinuousOn (fun x : ℝ => s (x • d)) (Icc a b) := fun a b hab =>
    hs.comp (by fun_prop) fun x hx => hball x (hab x hx)
  have fin : ∀ r, 0 ≤ r → r ≤ τ → r ≤ τ' → σ r = σ' r → σ 0 = σ' 0 := fun r h0 h1 h2 h3 =>
    hu 0 r σ σ' (hσ.1.mono (Icc_subset_Icc_right h1)) (hσ'.1.mono (Icc_subset_Icc_right h2))
      (fun t ht => ⟨(hσ.2 t ⟨ht.1, ht.2.trans h1⟩).1, (hσ'.2 t ⟨ht.1, ht.2.trans h2⟩).1, by
        rw [(hσ.2 t ⟨ht.1, ht.2.trans h1⟩).2, (hσ'.2 t ⟨ht.1, ht.2.trans h2⟩).2]⟩)
      ⟨r, ⟨h0, le_rfl⟩, h3⟩ 0 ⟨le_rfl, h0⟩
  rcases le_total τ τ' with hle | hle
  · have hab : ∀ x ∈ Icc τ τ', |x - τ| ≤ |τ' - τ| := fun x hx => by
      rw [abs_of_nonneg (sub_nonneg.2 hx.1), abs_of_nonneg (sub_nonneg.2 hle)]; linarith [hx.2]
    have := hu τ τ' (fun x => s (x • d)) σ' (hcs _ _ hab) (hσ'.1.mono (Icc_subset_Icc_left hτ))
      (fun t ht => ⟨(hs1 _ (hball t (hab t ht))).1, (hσ'.2 t ⟨hτ.trans ht.1, ht.2⟩).1, by
        rw [(hs1 _ (hball t (hab t ht))).2, (hσ'.2 t ⟨hτ.trans ht.1, ht.2⟩).2, zero_add]⟩)
      ⟨τ', ⟨hle, le_rfl⟩, he.symm⟩ τ ⟨le_rfl, hle⟩
    exact fin τ hτ le_rfl hle (by rw [← this]; exact hs0.symm)
  · have hab : ∀ x ∈ Icc τ' τ, |x - τ| ≤ |τ' - τ| := fun x hx => by
      rw [abs_of_nonpos (sub_nonpos.2 hx.2), abs_of_nonpos (sub_nonpos.2 hle)]; linarith [hx.1]
    have := hu τ' τ (fun x => s (x • d)) σ (hcs _ _ hab) (hσ.1.mono (Icc_subset_Icc_left hτ'))
      (fun t ht => ⟨(hs1 _ (hball t (hab t ht))).1, (hσ.2 t ⟨hτ'.trans ht.1, ht.2⟩).1, by
        rw [(hs1 _ (hball t (hab t ht))).2, (hσ.2 t ⟨hτ'.trans ht.1, ht.2⟩).2, zero_add]⟩)
      ⟨τ, ⟨hle, le_rfl⟩, hs0⟩ τ' ⟨le_rfl, hle⟩
    exact fin τ' hτ' hle le_rfl (by rw [← this]; exact he.symm)

theorem isChainPolynomialMap_differentiableAt (h1 : K1) {C : KhovanskiiChain X} (hC : Smooth C) {d : ℕ} {F : X → V} (hF : IsChainPolynomialMap C d F) {x : X}
    (hx : x ∈ C.U) : DifferentiableAt ℝ F x :=
  (((h1 X C).1 hC V d F hF).differentiableOn one_ne_zero).differentiableAt (hC.1.mem_nhds hx)

theorem isChainPolynomialMap_fderiv (h1 : K1) {C : KhovanskiiChain X} {α d : ℕ} {ξ : X → X →L[ℝ] X} (hC : Nice C α ξ) {F : X → V}
    (hF : IsChainPolynomialMap C d F) (e : X) : IsChainPolynomialMap C (d + α) (fun x => fderiv ℝ F x (ξ x e)) := by
  intro l
  refine .congr (fun x hx => ?_) ((h1 X C).2.1 α ξ d _ hC (hF l) e)
  have := (l.hasFDerivAt.comp x (isChainPolynomialMap_differentiableAt h1 hC.smooth hF hx).hasFDerivAt).fderiv
  show _ = fderiv ℝ (l ∘ F) x (ξ x e)
  rw [this]; rfl

end

end ModularCurvesEffective.K.KhovanskiiArcs
