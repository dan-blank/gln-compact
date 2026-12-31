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

variable (F Z τ W C L ξ a) in
structure Tends : Prop where
  mem (i : ℕ) : ξ i ∈ F.polys
  slim : ∀ ε > 0, ∀ᶠ i in atTop, ∀ U, Spot F τ W C L U → HasScaleNormBound F Z U (ξ i) a ε

theorem norm_co_le (h : Sized g R) (l) : ‖F.co l g‖ ≤ R * F.K := norm_X_le g.2.one h.pos ⟨_, univ_mem, on_of_mem h.one.1⟩ ⟨_, univ_mem, on_of_mem h.one.2⟩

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

def Lives (b : ℂ) (Γ : P → ℝ) : Prop := ∀ k p, ∀ x ∈ (A k).Ω, (A k).At p x → Γ p ≠ 0 → ∃ c, c ^ 4 = b ^ 4 ∧ ‖detAt x - c‖ ≤ ‖b‖ / 16

variable (Z τ V₀ W ω Δ b G) in
structure IsSeries : Prop where
  bound {g : F.coords} {R : ℝ} : OnBase Z g R → Lives A b (F.z * g.1) → ∃ B ≥ 0, ∀ L, Tends F Z τ W V₀ L (poly g <| G ·) B
  frozen (L : ℕ) : ∀ ε > 0, ∀ᶠ i in atTop, ∀ U, Spot F τ W V₀ L U → ((∀ k, (A k).Escapes F.z U) → ∀ g, F.cls (F.near F.z U) (poly g (G i)) = 0) ∧
    ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → ∃ Θ v, HasForm (A k) x (m + 1) Θ v ∧
      (∀ c, c ^ 4 = b ^ 4 → ‖detAt x - c‖ < ‖b‖ / 8 → Size ((A k).short x) (2 * (m + 1)) (v - (ω k x + Δ k c x).1) ε) ∧
      ∀ {g R}, Sized g R → Lives A b (F.z * g.1) ∨ (∀ᶠ p in U, 0 < sector A b V₀ p) →
        ‖F.cls (F.near F.z U) (poly g (G i)) - F.co (F.near F.z U) g * F.cls (F.near F.z U) Θ‖ ≤ ε * (R * linearApproxConst m F)

variable {A}

theorem IsSeries.factor (h : IsSeries Z τ V₀ W b A ω Δ G) (L) {ε} (p : 0 < ε) : ∀ᶠ i in atTop, ∀ U, Spot F τ W V₀ L U → ∃ Θ, ∀ {g R}, Sized g R →
    Lives A b (F.z * g.1) ∨ (∀ᶠ p in U, 0 < sector A b V₀ p) → ‖F.cls (F.near F.z U) (poly g (G i)) - F.co (F.near F.z U) g * Θ‖ ≤ ε * (R * linearApproxConst m F) := by
  filter_upwards [h.frozen L ε p] with i h U spot
  by_cases! conv : ∃ k, ∃ x ∈ (A k).Ω, (A k).Converges U x
  · obtain ⟨k, x, mem, conv⟩ := conv
    obtain ⟨_, _, -, -, le⟩ := (h U spot).2 k x mem conv
    exact ⟨_, le⟩
  exact ⟨0, fun s _ => by have := s.pos; have := linearApproxConst_pos (F := F) (m := m); rw [(h U spot).1 (⟨spot.fin.1, conv ·⟩), mul_zero, sub_zero, norm_zero]; positivity⟩

theorem IsSeries.cross (h : IsSeries Z τ V₀ W b A ω Δ G) (s : Sized g R) (s' : Sized g' R') (lives : Lives A b (F.z * g.1)) (L) {ε} (p : 0 < ε) : ∀ᶠ i in atTop, ∀ U,
    Spot F τ W V₀ L U → Lives A b (F.z * g'.1) ∨ (∀ᶠ p in U, 0 < sector A b V₀ p) →
      ‖F.cls (F.near F.z U) (X (F.z * g'.1) * poly g (G i) - X (F.z * g.1) * poly g' (G i))‖ ≤ ε * (2 * R * R' * F.K * linearApproxConst m F) := by
  filter_upwards [h.factor L p] with i h U spot on
  obtain ⟨Θ, le⟩ := h U spot
  convert norm_sub_le_of_le (norm_mul_le_of_le (norm_co_le s' _) (le s (.inl lives))) (norm_mul_le_of_le (norm_co_le s _) (le s' on)) using 1
  · simp only [map_sub, map_mul, co_apply]; congr 1; ring
  ring

end Single

end FormsAsCovers.Infinity.True
