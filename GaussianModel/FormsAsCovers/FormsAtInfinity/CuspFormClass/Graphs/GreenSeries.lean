import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.NonresonantCuspForms

namespace FormsAsCovers.Infinity.True

open Tests Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)

variable {P ι : Type} {Y : Space P} {k m : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V V₀ W D C Γ : P → ℝ} {L : ℕ} {U : Ultrafilter P} {ζ ξ : ℕ → Tests.Poly P}
  {y₀ η a c R R' : ℝ} {g g' : F.coords} {b : ℂ}

theorem IsSlender.inside {A : Norm.Atlas k F.toFibre} (h : IsSlender A.At F.z τ V W y₀ η) (fit : Fit A y₀) (py : 0 < y₀) : Thom.Inside A y₀ V := by
  obtain ⟨C, wide⟩ := h.wide
  refine ⟨2 + Real.exp 1 + Real.exp 1 + y₀ / 2, y₀ / 2, by positivity, half_lt_self py, fun x mem => ?_⟩
  obtain ⟨U, conv, on⟩ := exists_converges mem
  replace wide {p} (on : 0 < V p) y (m : y ∈ A.Ω) a := wide p y a (A.ne m).2.2 (fit.small m) (on.trans_le (h.le p))
  have det := norm_pos_iff.2 (A.ne mem.1).2.2
  have y : ‖yAt x‖ ≤ y₀ / 2 := mem_of_converges conv mem.1 (continuousAt_y mem.1) isClosed_Iic <| on.mono fun p on y m a => (wide on y m a).2.1.trans <|
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith [div_nonneg (on.le.trans (h.le p)) (show 0 ≤ F.z p from F.nonneg p)]))
  have d : |‖detAt x‖.log| ≤ 1 := mem_of_converges (S := Set.Iic 1) conv mem.1 (Polar.continuous_det.continuousAt.norm.log det.ne').abs (isClosed_Iic (a := 1)) <|
    on.mono fun p on y m a => (wide on y m a).1
  rw [abs_le] at d
  exact ⟨y, by linarith [(Real.log_le_iff_le_exp det).1 d.2, (Real.log_le_iff_le_exp (y := 1) (inv_pos.2 det)).1 (by rw [Real.log_inv]; exact neg_le.1 d.1)]⟩

namespace Single

variable (F τ W C L U) in
structure Spot : Prop where
  fin : IsFinite F τ U
  level : ∃ l < L, Level F W l U
  on : ∀ᶠ p in U, 0 < C p

theorem Spot.mono (h : Spot F τ W C L U) (le : C ≤ V) : Spot F τ W V L U := { h with on := h.on.mono fun p l => l.trans_le (le p) }

noncomputable def roots (b : ℂ) : Finset ℂ := Polynomial.nthRootsFinset 4 (b ^ 4)

@[simp] theorem mem_roots {c} : c ∈ roots b ↔ c ^ 4 = b ^ 4 := by simp [roots]

theorem roots_apart : ∀ c ∈ roots b, ∀ d ∈ roots b, ‖c - d‖ ≤ 4 * (‖b‖ / 8) → c = d := fun c i d j le => by
  rw [mem_roots] at i j
  have e : ‖d‖ = ‖b‖ := by simpa using congrArg norm j
  obtain ⟨u, big, rfl⟩ | same : (∃ u : ℂ, 1 ≤ |(u - 1).re| ∧ c = u * d) ∨ c = d := by
    have : (c - d) * ((c - -1 * d) * ((c - .I * d) * (c - -.I * d))) = 0 := by linear_combination i - j - (c ^ 2 - d ^ 2) * d ^ 2 * Complex.I_sq
    simp only [mul_eq_zero, sub_eq_zero] at this
    refine this.symm.imp_left ?_; rintro (e | e | e) <;> exact ⟨_, by norm_num, e⟩
  swap; · exact same
  rw [← sub_one_mul, norm_mul, ← e] at le
  rw [norm_le_zero_iff.1 (show ‖d‖ ≤ 0 by nlinarith [Complex.abs_re_le_norm (u - 1), norm_nonneg d]), mul_zero]

variable (A : ι → Norm.Atlas (m + 2) F.toFibre) {ω : ι → Point (m + 2) → Jet (m + 2)} {Δ : ι → ℂ → Point (m + 2) → Jet (m + 2)} {G : ℕ → List (Term F (m + 1))}

variable (Z τ V W y₀ η) in
structure Charted : Prop where
  slender (k : ι) : IsSlender (A k).At F.z τ V W y₀ η
  fit (k : ι) : Fit (A k) y₀
  one : y₀ ≤ 1
  narrow (k : ι) : IsNarrow (A k) Z.1
  apart {j k : ι} {p x y} : (A j).At p x → (A k).At p y → x ∈ (A j).Ω → y ∈ (A k).Ω → j = k
  unique {k : ι} {p x y} : (A k).At p x → (A k).At p y → detAt y = detAt x

noncomputable def sector (b : ℂ) (V : P → ℝ) : P → ℝ := {p | ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → ∃ c ∈ roots b, ‖detAt x - c‖ ≤ ‖b‖ / 8}.indicator V

variable {A}

end Single

end FormsAsCovers.Infinity.True
