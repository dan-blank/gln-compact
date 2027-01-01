import GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.RealStepGenericMatrix

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing MeasureTheory ZeroObject

variable {r : ℕ} {s : Setting r} {σ τ ρ : Stability s.D} {η : ℚ} {C C' K : ℝ} {t : s.D → ℝ}

def Bound (σ : Stability s.D) (e : ℚ) (φ : ℝ) (t : s.D → ℝ) (A : ℝ) : Prop :=
  ∀ R, ∃ W ≥ 0, ∀ Y, (σ.comap (s.T e)).above (-R) Y → (σ.comap (s.T (-e))).below R Y → |t Y| ≤ A * σ.mass Y +
    W * ((σ.comap (s.T e)).mass ((σ.comap (s.T e)).lo (-φ) Y) + (σ.comap (s.T (-e))).mass ((σ.comap (s.T (-e))).hi φ Y))

def Transfer (σ τ : Stability s.D) (C : ℝ) : Prop := ∀ e φ ψ t, ∀ A ≥ 0, ψ < φ → TriAdditive t → Bound σ e φ t A →
  ∃ u, TriAdditive u ∧ Bound τ e ψ u (C * A) ∧ ∀ M ≥ 0, (∀ X, |u X| ≤ M * τ.mass X) → ∀ X, |t X| ≤ C * M * σ.mass X

theorem Bound.mono {e φ ψ A B} (h : Bound σ e φ t A) (l : ψ ≤ φ) (k : A ≤ B) : Bound σ e ψ t B := fun R => (h R).imp fun _ h => ⟨h.1, fun Y a b =>
  (h.2 Y a b).trans (add_le_add (mul_le_mul_of_nonneg_right k (by simp))
    (mul_le_mul_of_nonneg_left (add_le_add (Stability.monotone_mass_lo _ Y (neg_le_neg l)) (Stability.antitone_mass_hi _ Y l)) h.1))⟩

theorem Transfer.refl (σ : Stability s.D) : Transfer σ σ 1 := fun _ _ _ t _ _ l a b => ⟨t, a, b.mono l.le (by simp), by simp⟩

theorem Transfer.trans (h : Transfer σ τ C) (k : Transfer τ ρ C') (p : 0 ≤ C) (p' : 0 ≤ C') : Transfer σ ρ (C * C') := fun e φ ψ t A A0 l a b => by
  obtain ⟨χ, l, l'⟩ := exists_between l
  obtain ⟨u, a, b, c⟩ := h e φ χ t A A0 l' a b
  obtain ⟨v, a, b, d⟩ := k e χ ψ u _ (by positivity) l a b
  exact ⟨v, a, b.mono le_rfl (by linarith), fun M M0 x X => (c _ (by positivity) (d M M0 x) X).trans (by linarith)⟩

theorem exists_ranks (r : ℕ) (u v : ℝ) (U : Set ℝ) (h : ∀ t ∈ Icc u v, ∃ θ ∈ U, |t - θ| < π / 2) :
    ∃ (Θ : Finset U) (c : ℝ), 0 ≤ c ∧ ∀ {s : Setting r} {σ : Stability s.D} X M, σ.Between u v X → (∀ θ ∈ Θ, σ.rk θ X ≤ M) → σ.mass X ≤ c * M := by
  obtain ⟨Θ, cover⟩ := (isCompact_Icc (a := u) (b := v)).elim_finite_subcover (fun θ : U => {t | 0 < Stability.arch (t - θ)})
    (fun _ => isOpen_lt continuous_const (by fun_prop)) fun t m => let ⟨θ, m, l⟩ := h t m
      mem_iUnion.2 ⟨⟨θ, m⟩, (cos_pos_of_mem_Ioo (abs_lt.1 l)).trans_eq (Stability.arch_of_le l.le).symm⟩
  obtain ⟨c, pos, le⟩ := (isCompact_Icc (a := u) (b := v)).exists_forall_le' (f := fun t => ∑ θ ∈ Θ, Stability.arch (t - θ)) (a := 0) (by fun_prop)
    fun t m => Finset.sum_pos' (by simp) (let ⟨θ, m, p⟩ := mem_iUnion₂.1 (cover m); ⟨θ, m, p⟩)
  refine ⟨Θ, Θ.card / c, by positivity, fun {s σ} X M b l => ?_⟩
  have := σ.mass_mul_le_integral (σ.integrable (by fun_prop) X) ((σ.ae_of_between b).mono le)
  rw [integral_finsetSum _ fun _ _ => σ.integrable (by fun_prop) X] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, ← nsmul_eq_mul]; exact this.trans (Finset.sum_le_card_nsmul _ _ _ l)

theorem additive_pow (h : TriAdditive t) (X) : ∀ n, t (pow X n) = n * t X
  | 0 => by simpa [pow] using h.zero (isZero_zero _)
  | n + 1 => by rw [pow, h.biprod, additive_pow h X n]; push_cast; ring

theorem cuts_pow {θ A X B} (h : σ.Cuts θ A X B) (n) : σ.below θ (pow A n) ∧ σ.above θ (pow B n) := by
  induction n with
  | zero => exact ⟨.zero (isZero_zero _), .zero (isZero_zero _)⟩
  | succ n k => exact ⟨k.1.biprod h.2, k.2.biprod h.3⟩

theorem mass_cut_pow (σ : Stability s.D) (θ X n) : σ.mass (σ.lo θ (pow X n)) ≤ n * σ.mass (σ.lo θ X) ∧ σ.mass (σ.hi θ (pow X n)) ≤ n * σ.mass (σ.hi θ X) := by
  have e (A B) : σ.mass (σ.lo θ (A ⊞ B)) = σ.mass (σ.lo θ A) + σ.mass (σ.lo θ B) := by rw [σ.mass_iso (σ.nonempty_lo_biprod θ A B).some, σ.mass_biprod]
  exact ⟨pow_le (μ := fun X => σ.mass (σ.lo θ X)) (σ.mass_lo_eq_zero.2 (.zero (isZero_zero _))) (fun A B => (e A B).le) X n,
    pow_le (μ := fun X => σ.mass (σ.hi θ X)) (σ.mass_hi_eq_zero.2 (.zero (isZero_zero _))) (fun A B => by
      linarith [e A B, σ.mass_lo_add_hi θ A, σ.mass_lo_add_hi θ B, σ.mass_lo_add_hi θ (A ⊞ B), σ.mass_biprod A B]) X n⟩

end FormsAsCovers.Hall.Angles.Regular
