import GaussianModel.SteinbergRankThree.Line.Theta.DivisorApproximation
import GaussianModel.MaassForms.TwoLegs.Theta.LimitInequalities
import GaussianModel.SteinbergRankThree.Line.ExactFrameReduction
import GaussianModel.SteinbergRankThree.Line.Sites.IdeleModulus

noncomputable section
namespace SteinbergRankThree.Line.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Legs Maass.Legs.Theta Filter Topology Finset
open GaussianFoundations.Ideles (pnorm pnorm_pos one_lt_pnorm')
open scoped Classical BigOperators

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {𝔩 : Ideles.Place F} {L k : Lin} [World L] [Tensor k] {𝓜 : Matrices τ F Adic.Admissible L}
  {𝒱 : Ultrafilter ℕ} {hat : Point (FieldUltrapower 𝒱 L) k} {δ ε M s c : ℝ} {μ : Away 𝔩 → L.Sub Unit} {j : ℤ} {X : ℕ → Marked F L} {R : Set Site}

theorem Marking.pull (h : Marking μ M δ) (g : (Away 𝔩)ˣ) : Marking (fun v => μ (g • v)) (M / modulus g) δ := by
  have p := modulus_pos g
  refine ⟨div_pos h.pos p, fun _ => h.neutral _, h.rk_eq, fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨D, m, l⟩ := h.outer ε e
    exact ⟨Line.pull g D, by grw [mass_pull, m, div_mul_eq_mul_div], fun _ => l _⟩
  obtain ⟨I, D, a, b, c⟩ := h.inner ε e
  refine ⟨I, fun Y => Line.pull g (D Y), fun Y m => ?_, ?_, fun j Z => ?_⟩
  · obtain ⟨t, ⟨v, e⟩, l⟩ := a Y m
    exact ⟨t, ⟨g⁻¹ • v, by simpa only [smul_inv_smul]⟩, fun _ => l _⟩
  all_goals simp only [mass_pull, div_mul_eq_mul_div, ← sum_div]; gcongr ?_ / _
  exact c j Z

def sample (r : ℤ) (D : Div 𝔩) : F →₀ ℝ := .ofSupportFinite (fun a => if a ∈ disc 𝔩 r then D (addr 𝔩 a) else 0) <|
  (finite_sites (hasCompactSupport_div D) r 0).subset fun a h => by
    obtain ⟨m, n⟩ := Classical.not_imp.1 (mt ite_eq_right_iff.2 h)
    exact ⟨m, subset_tsupport _ (by rwa [zero_add])⟩

@[simp] theorem sample_apply (r) (D : Div 𝔩) (a) : sample r D a = if a ∈ disc 𝔩 r then D (addr 𝔩 a) else 0 := by
  simp [sample, Finsupp.ofSupportFinite_coe]

theorem sample_nonneg (r) (D : Div 𝔩) : 0 ≤ sample r D := fun a => by rw [sample_apply]; split <;> simp

theorem of_sample {r} {D : Div 𝔩} {x} (h : sample r D x ≠ 0) : x ∈ disc 𝔩 r ∧ sample r D x = D (addr 𝔩 x) ∧ D (addr 𝔩 x) ≠ 0 := by
  simp_all

theorem tendsto_sample (j : ℤ) (D : Div 𝔩) :
    Tendsto (fun m : ℕ => (sample (m + j) D).sum (fun _ t => t) / (pnorm 𝔩 : ℝ) ^ (m + j)) atTop (𝓝 D.mass) := by
  rw [mass_div]
  refine (tendsto_sum_sites (continuous_div D) (hasCompactSupport_div D) (tendsto_atTop_add_const_right _ j tendsto_natCast_atTop_atTop) 0).congr fun m => ?_
  rw [Finsupp.sum, ← finsum_eq_sum_of_support_subset _ (by simp)]
  simp [finsum_eq_if]

def AreBoxes (μ : Away 𝔩 → L.Sub Unit) (j : ℤ) (X : ℕ → Marked F L) : Prop := ∀ (m : ℕ) a, X m a = if a ∈ disc 𝔩 (m + j) then μ (addr 𝔩 a) else ⊤

theorem Marking.tendsto_card (h : Marking μ M δ) (b : AreBoxes μ j X) : Tendsto (fun m : ℕ => #(X m).support / (pnorm 𝔩 : ℝ) ^ (m + j)) atTop (𝓝 M) := by
  refine tendsto_order.2 ⟨fun t l => ?_, fun t l => ?_⟩ <;> obtain ⟨ε, p, l⟩ := exists_pos_mul_lt (sub_pos.2 l) M
  · obtain ⟨I, D, a, m, -⟩ := h.inner ε p
    have (v : Away 𝔩) : (∑ Y ∈ I, D Y) v ≤ if μ v = ⊤ then 0 else 1 := by
      rw [Divisor.sum_apply, sum_congr rfl (g := fun Y => if μ v = Y then D Y v else 0) fun Y i => by have := (a Y i).2.2 v; grind, sum_ite_eq]
      split_ifs with i t; exacts [((a _ i).1 t).elim, ((a _ i).2.2 v).1, le_rfl, zero_le_one]
    refine ((tendsto_sample j (∑ Y ∈ I, D Y)).eventually_const_lt (u := t) (by rw [Divisor.mass_sum]; linarith)).mono fun m l => l.trans_le ?_
    have key (x) (n : sample (m + j) (∑ Y ∈ I, D Y) x ≠ 0) : sample (m + j) (∑ Y ∈ I, D Y) x ≤ 1 ∧ X m x ≠ ⊤ := by
      obtain ⟨i, q, n⟩ := of_sample n
      have := this (addr 𝔩 x); have := Divisor.apply_pos.2 n
      rw [q, b]; grind
    gcongr
    grw [Finsupp.sum, sum_le_card_nsmul _ _ 1 fun x n => (key x (Finsupp.mem_support_iff.1 n)).1, nsmul_one]
    gcongr; exact fun x n => Marked.mem_support.2 (key x (Finsupp.mem_support_iff.1 n)).2
  obtain ⟨D, m, one⟩ := h.outer ε p
  refine ((tendsto_sample j D).eventually_lt_const (u := t) (by linarith)).mono fun m l => lt_of_le_of_lt ?_ l
  have key : ∀ x ∈ (X m).support, 1 ≤ sample (m + j) D x := fun a => by simp +contextual [b m, one]
  gcongr
  grw [← nsmul_one, card_nsmul_le_sum _ _ _ key]
  exact sum_le_sum_of_subset_of_nonneg (fun x i => Finsupp.mem_support_iff.2 (by linarith [key x i])) fun x _ _ => sample_nonneg _ D x

theorem Marking.eventually_mean (h : Marking μ M δ) (b : AreBoxes μ j X) : ∀ᶠ m in atTop, (X m).mean = 1 / 2 :=
  ((h.tendsto_card b).eventually_const_lt h.pos).mono fun m p => by
    rw [Marked.mean, expect_congr rfl (g := fun _ => 1 / 2) (fun a => by simp +contextual [b m, h.rk_eq]),
      expect_const (nonempty_iff_ne_empty.2 fun z => by simp [z] at p)]

variable (E : ExactLine 𝓜) {P : ℕ → Polys 𝓜} {T : Maass.Frame k (Shift 𝔩) (Away 𝔩)} {C : Curve k (Shift 𝔩) (Away 𝔩)}

theorem K_eq (r : SteinbergRankThree.Legs.Reduces (FieldUltraproduct.ultra 𝒱 _) hat j P T) (D) : T.K D = red hat fun m => (P m).K (sample (m + j) D) :=
  r.K fun _ _ => sample_apply ..

include E

variable {emb : PartialFieldEmb (Integers.constants L) k} (le : (𝒱 : Filter ℕ) ≤ atTop) (br : SteinbergRankThree.Legs.Bridge (FieldUltraproduct.ultra 𝒱 _) hat 𝓜 C) (const : ∀ Y, (red hat fun _ => Y) = emb Y)
  (h : Marking μ M δ) (b : AreBoxes μ j X) (s0 : 0 < s) (o : ∀ v, On R (μ v)) (cR : R.Countable)
  (big : ∀ᶠ m in atTop, c * (s * #(X m).support) ≤ count 𝓜 (X m) s (s * #(X m).support / 2))
include const b o

include le br h s0 cR big

end SteinbergRankThree.Line.Theta
