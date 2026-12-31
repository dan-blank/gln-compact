import GaussianModel.MaassForms.Factor.Basic

noncomputable section
namespace Maass.Factor
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {N N' M A A' B X : Ω.Sub Unit} {E E' : Divisor G P} {δ δ' η : ℝ} {T : Frame Ω G P}

variable (v) in
def Vanishes (E : Divisor G P) (N A : Ω.Sub Unit) (δ : ℝ) : Prop :=
  ∀ η > 0, ∀ᶠ T in late v.toGround, exc (N ⊓ T.K 0) (v.Γ T A ⊔ T.K E) ≤ T.unit * (δ + η)

theorem Γ_inf_const (m : T ∈ v.frames) (a : v.field A) (n : v.const N) (o : On T.sitesᶜ A) (o' : On T.sitesᶜ N) : v.Γ T (A ⊓ N) = v.Γ T A ⊓ N := by
  rw [v.Γ_inf m ⟨a, o⟩ ⟨v.const_le n, o'⟩, v.Γ_const m n o', inf_comm N, ← inf_assoc, inf_of_le_left (v.Γ_le T A)]

namespace Vanishes

theorem mono (h : Vanishes v E N A δ) (e : E' ≤ E) (n : N' ≤ N) (a : A ≤ A') (l : δ ≤ δ') : Vanishes v E' N' A' δ' := fun η p =>
  (h η p).mono fun T k => (excess_mono₃ (by gcongr) (by gcongr)).trans (k.trans (by have := T.unit_pos; gcongr))

theorem _root_.Maass.Factor.eventually_excess_inf_le_mul_add {ε : ℝ} (n : v.const N) (c : v.const M) (a : v.field A) (b : v.Subbundle₃ B) (l : B ≤ M) (d : v.Div E)
    (i : Indep N M ∧ Indep N B ∧ Indep A M ∧ Indep A B) (p : 0 < ε) : ∀ᶠ T in late v.toGround,
      exc (N ⊓ M ⊓ T.K 0) (v.Γ T (A ⊓ M ⊔ N ⊓ B) ⊔ T.K E) ≤ exc (N ⊓ T.K 0) (v.Γ T A ⊔ T.K E) * exc M B + T.unit * ε := by
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (rk N * E.mass)
  obtain ⟨W, fill⟩ := v.dist_Γ_val b p
  obtain ⟨R, _, _, _, _⟩ := exists_separate i
  have f := v.mem_field_of_bdl b
  filter_upwards [eventually_mem_frames, eventually_on_sites_compl N, eventually_on_sites_compl M, eventually_on_sites_compl A, eventually_on_sites_compl B, tendsto_frameWidth_atTop.eventually_ge_atTop (W + E.mass)] with T m oN om oa ob w
  let X := (v.Γ T A ⊔ T.K E) ⊓ (N ⊓ T.K 0)
  let S := X ⊓ M ⊔ N ⊓ v.Γ T B
  have ΓB : v.Γ T B ≤ M ⊓ T.K 0 := by simpa [v.Γ_const m c om] using v.Γ_mono T l
  have s : S ≤ N ⊓ M ⊓ T.K 0 := sup_le (by rw [inf_right_comm N]; exact inf_le_inf_right _ inf_le_right) (by rw [inf_assoc]; gcongr)
  have := le_of_cells (E := E) (fun D => exc (N ⊓ T.K 0) (X ⊔ T.K D) * exc M B + rk N * (η * T.unit * D.mass) - exc (N ⊓ M ⊓ T.K 0) (S ⊔ T.K D))
    (fill.mono fun β fill D y _ le => by
      have le := le_self_add.trans le
      have q : T.K (D + β.about y) ≤ T.K D := T.K_anti le_self_add
      have : On Rᶜ (v.val y B) := (v.val y).on f ‹_›
      have := (v.val y).on f ob
      have r : exc M (v.val y B) = exc M B := by
        rw [excess_of_ge₂ l, excess_of_ge₂ (((v.val y).mono f (v.const_le c) l).trans (v.val_const y c).le), (v.val y).rk_eq f]
      have fill := fill _ (v.sub_mem m (d.mono le)) (by simp; linarith [Divisor.mass_mono le]) ob y
      rw [dist_comm, v.Γ_sub m ⟨f, ob⟩ (d.mono le)] at fill
      have fill : exc (v.val y B ⊓ T.K D) (v.Γ T B ⊔ T.K (D + β.about y)) ≤ _ :=
        (excess_mono₃ (by simp [Frame.mark]) (sup_le_sup inf_le_left (by simp))).trans ((excess_le_dist₂ ..).trans fill)
      rw [excess_graded₂ s q, excess_graded₂ (s := X) inf_le_right q, inf_assoc N (T.K 0), inf_assoc (N ⊓ M), inf_of_le_right (T.K_le D)]
      have e₁ : exc (N ⊓ T.K D ⊓ M) ((X ⊔ T.K (D + β.about y)) ⊔ v.val y B) = _ := excess_inf_sup_eq_mul₃ (by unfold X; apart)
      rw [← excess_inf_right_of_le _ le_rfl, ker_times (by unfold X; apart), r] at e₁
      have e₂ : exc (v.val y B ⊓ T.K D ⊓ N) ((v.Γ T B ⊔ T.K (D + β.about y)) ⊓ N) = _ := isProduct_inf.excess_tensor_eq (by apart) (by apart)
      have e₃ : (X ⊔ T.K (D + β.about y)) ⊓ M = _ := Indep.sup_inf (by unfold X; apart) (by apart)
      rw [Indep.sup_inf (by apart) (by apart)] at e₂
      set K := T.K (D + β.about y)
      have i₁ : exc (N ⊓ M ⊓ T.K D) (v.val y B ⊓ T.K D ⊓ N ⊔ (S ⊔ K)) ≤ _ := e₁.le.trans' (excess_mono₃ (inf_right_comm ..).le (sup_le
        (le_sup_of_le_right ((inf_le_inf_right _ inf_le_left).trans (e₃.le.trans (sup_le_sup le_sup_left inf_le_left))))
        (le_sup_of_le_left fun _ h => ⟨⟨h.2.1, h.1.2⟩, h.1.1⟩)))
      have i₂ : exc (v.val y B ⊓ T.K D ⊓ N) (S ⊔ K) ≤ _ := e₂.le.trans' (excess_mono₃ le_rfl (sup_le_sup (le_sup_of_le_right (inf_comm ..).le) inf_le_left))
      simp only [Divisor.mass_add, Divisor.mass_about, Frame.sub_unit] at fill ⊢
      linarith [excess_le_excess_sup_add (N ⊓ M ⊓ T.K D) (v.val y B ⊓ T.K D ⊓ N) (S ⊔ K), mul_le_mul_of_nonneg_left fill (rk_nonneg N)])
  have z (Y Z) : exc (Y ⊓ T.K 0) (Z ⊔ T.K 0) = 0 := excess_eq_zero₂.2 (inf_le_right.trans le_sup_right)
  simp only [z, Divisor.mass_zero] at this
  have k : exc (N ⊓ T.K 0) (X ⊔ T.K E) ≤ _ := (excess_mono₃ le_rfl le_sup_left).trans (excess_inf_right_of_le _ le_rfl).le
  refine (excess_mono₃ le_rfl (sup_le (sup_le ?_ ?_ : S ≤ _) le_sup_right)).trans (by
    linarith [mul_le_mul_of_nonneg_left k (exc_nonneg M B), mul_lt_mul_of_pos_left small T.unit_pos])
  · refine (inf_le_inf_right _ inf_le_left).trans ?_
    rw [Indep.sup_inf (by apart) (by apart), ← Γ_inf_const m a c oa om]
    exact sup_le_sup (v.Γ_mono T le_sup_left) inf_le_left
  · rw [inf_comm, ← Γ_inf_const m f n ob oN, inf_comm]
    exact le_sup_of_le_left (v.Γ_mono T le_sup_right)

theorem times (h : Vanishes v E N A δ) (n : v.const N) (c : v.const M) (a : v.field A) (b : v.Subbundle₃ B) (l : B ≤ M) (d : v.Div E)
    (i : Indep N M ∧ Indep N B ∧ Indep A M ∧ Indep A B) : Vanishes v E (N ⊓ M) (A ⊓ M ⊔ N ⊓ B) (δ * exc M B) := fun ε p => by
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (exc M B + 1)
  filter_upwards [h η p, eventually_excess_inf_le_mul_add n c a b l d i p] with T h k
  linarith [mul_le_mul_of_nonneg_right h (exc_nonneg M B), mul_lt_mul_of_pos_left small T.unit_pos]

end Vanishes

end Maass.Factor
