import GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Mixture

namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms
open scoped ENNReal

variable {𝔾 : Type} [Group 𝔾] {φ ψ : 𝔾 → ℝ≥0∞} {s t : ℝ≥0∞}

def InMean (φ : 𝔾 → ℝ≥0∞) (s : ℝ≥0∞) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (γ : I → 𝔾), ∀ g, ∑ i, φ (g * γ i) ≤ Fintype.card I * s

namespace InMean

theorem exists_le : InMean φ s → ∃ g, φ g ≤ s := fun ⟨_, _, _, _, h⟩ =>
  (ENNReal.exists_le_of_sum_le Finset.univ_nonempty (g := fun _ => s) ((h 1).trans (by simp))).elim fun _ h => ⟨_, h.2⟩

theorem mono : InMean φ s → (∀ g, ψ g ≤ φ g) → s ≤ t → InMean ψ t := fun ⟨I, _, n, γ, h⟩ a b =>
  ⟨I, _, n, γ, fun g => (Finset.sum_le_sum fun _ _ => a _).trans ((h g).trans (mul_le_mul_right b _))⟩

theorem mul (c : ℝ≥0∞) : InMean φ s → InMean (c * φ ·) (c * s) := fun ⟨I, _, n, γ, h⟩ =>
  ⟨I, ‹_›, n, γ, fun g => by grw [← Finset.mul_sum, h, mul_left_comm]⟩

theorem add_const (c : ℝ≥0∞) : InMean φ s → InMean (φ · + c) (s + c) := fun ⟨I, _, n, γ, h⟩ =>
  ⟨I, ‹_›, n, γ, fun g => by grw [Finset.sum_add_distrib, h]; simp [mul_add]⟩

end InMean

theorem Mixture.exists_mean {R ι : Type} [Sections R] [MulSemiringAction 𝔾 R] {p q : ι → R} {w : ι → ℝ} {Y : Space R} (sym : Y.Symmetric 𝔾) (h : Mixture 𝔾 p q)
    (m : ∀ i, p i ∈ sec R (w i)) : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (γ : I → 𝔾), ∀ (g : 𝔾) {Y' : Space R} {T X}, Y'.Sources w T X →
      ∑ k, Y'.len (⨆ i, Y'.times ((g * γ k) • p i) (X i)) = Fintype.card I * Y'.len (⨆ i, Y'.times (g • q i) (X i)) := by
  induction h with
  | base g => exact ⟨Unit, inferInstance, inferInstance, fun _ => g, by simp [mul_smul]⟩
  | @mix E q q' h h' u a b i j =>
    obtain ⟨I, _, _, α, i⟩ := i; obtain ⟨J, _, _, β, j⟩ := j
    refine ⟨J × I ⊕ I × J, inferInstance, inferInstance, Sum.elim (α ·.2) (β ·.2), fun g Y' T X x => ?_⟩
    have e (i j) := sym.const g (u.const i j)
    have pass {s} (a : Passes E s) : Passes E (g • s) := fun i j => by simpa [e] using congrArg (g • ·) (a i j)
    have := congrArg ENNReal.toReal (Y'.len_mix u (pass <| a ·) (pass <| b ·) (x.kept · u)) |>.symm.trans
      (ENNReal.toReal_add (Y'.ne_top (x.iSup_le ((h.smul sym g).mem sym m))) (Y'.ne_top (x.iSup_le ((h'.smul sym g).mem sym m))))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← Space.len.eq_1] at this
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, i g x, j g x, smul_add, smul_mul', e]
    simp; linear_combination -(Fintype.card I * Fintype.card J : ℝ) * this

end FormsAsCovers.Blur
