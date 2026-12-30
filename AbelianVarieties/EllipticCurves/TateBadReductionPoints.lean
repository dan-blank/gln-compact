import AbelianVarieties.EllipticCurves.TateAlgorithmTermination

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

variable (R K) in
noncomputable abbrev val := (IsDiscreteValuationRing.maximalIdeal R).valuation K

instance : (V.baseChange K).IsIntegral (val R K).integer := by
  apply isIntegral_of_exists_lift <;>
    exact ⟨⟨algebraMap R K _, IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _⟩, rfl⟩

variable (K V) in
noncomputable abbrev good := E₀ (V.baseChange K) (val R K)

lemma nonsingular_smul (W : WeierstrassCurve K) (γ : VariableChange K) {x y : K}
    (h : (γ • W).toAffine.Nonsingular x y) :
    W.toAffine.Nonsingular (γ.u ^ 2 * x + γ.r) (γ.u ^ 3 * y + γ.u ^ 2 * γ.s * x + γ.t) := by
  have hu := γ.u.ne_zero
  simp only [Affine.nonsingular_iff', Affine.equation_iff, ← not_and_or, variableChange_def,
    Units.val_inv_eq_inv_val, ne_eq] at h ⊢
  refine ⟨?_, fun ⟨h₁, h₂⟩ => h.2 ⟨?_, ?_⟩⟩
  · have := h.1
    field_simp at this
    linear_combination this
  · field_simp
    linear_combination h₁ + γ.s * h₂
  · field_simp
    linear_combination h₂

lemma add_eq_zero_of_chord {W : WeierstrassCurve K} {P Q S : W.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hS : S ≠ 0) (h0 : P + Q ≠ 0) {l n : K} (h₁ : yc P = l * xc P + n)
    (h₂ : yc Q = l * xc Q + n) (h₃ : yc S = l * xc S + n)
    (h₄ : xc P + xc Q + xc S = l ^ 2 + W.a₁ * l - W.a₂)
    (h₅ : xc P * xc Q + xc Q * xc S + xc S * xc P = W.a₄ - 2 * l * n - W.a₁ * n - W.a₃ * l) :
    S = -(P + Q) := by
  obtain ⟨l', n', e₁, e₂, e₃, e₄, e₅⟩ := chord hP hQ (neg_ne_zero.2 h0) (add_neg_cancel _)
  obtain rfl : l = l' := by
    by_contra hl
    have hx : xc P = xc Q := mul_left_cancel₀ (sub_ne_zero.2 hl) (by
      linear_combination e₁ - e₂ - h₁ + h₂)
    refine h0 (eq_neg_iff_add_eq_zero.1 (pt_ext hP (neg_ne_zero.2 hQ) (by simpa) ?_))
    apply mul_left_cancel₀ (sub_ne_zero.2 hl)
    obtain rfl : n = yc Q - l * xc Q := by linear_combination -h₂
    obtain rfl : n' = yc Q - l' * xc Q := by linear_combination -e₂
    rw [yCoord_neg hQ, h₁]
    rw [hx] at *
    linear_combination h₅ - e₅ - 2 * xc Q * (h₄ - e₄)
  have hx : xc S = xc (-(P + Q)) := by linear_combination h₄ - e₄
  exact pt_ext hS (neg_ne_zero.2 h0) hx (by linear_combination h₃ - e₃ - h₁ + e₁ + l * hx)

theorem exists_pointEquiv (W : WeierstrassCurve K) (γ : VariableChange K) :
    ∃ e : (γ • W).toAffine.Point ≃+ W.toAffine.Point, ∀ P ≠ 0,
      xc (e P) = γ.u ^ 2 * xc P + γ.r ∧
        yc (e P) = γ.u ^ 3 * yc P + γ.u ^ 2 * γ.s * xc P + γ.t := by
  have hu := γ.u.ne_zero
  obtain ⟨k₁, k₂, k₃, k₄, -⟩ := smul_a γ W
  obtain ⟨f, f0, hf⟩ : ∃ f : (γ • W).toAffine.Point → W.toAffine.Point, f 0 = 0 ∧ ∀ P ≠ 0, f P ≠ 0 ∧
      xc (f P) = γ.u ^ 2 * xc P + γ.r ∧ yc (f P) = γ.u ^ 3 * yc P + γ.u ^ 2 * γ.s * xc P + γ.t :=
    ⟨fun | .zero => 0 | .some _ _ h => .some _ _ (nonsingular_smul W γ h), rfl,
      fun | .zero, h => (h rfl).elim | .some .., _ => ⟨nofun, rfl, rfl⟩⟩
  have neg (P) (h : P ≠ 0) : f (-P) = -f P := by
    obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := And.intro (hf P h) (hf _ (neg_ne_zero.2 h))
    refine pt_ext h₄ (neg_ne_zero.2 h₁) (by simp [h₂, h₅]) ?_
    rw [h₆, yCoord_neg h, yCoord_neg h₁, h₂, h₃, xCoord_neg₆]
    grind
  have inj (P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (e : f P = f Q) : P = Q := by
    obtain ⟨⟨-, h₂, h₃⟩, -, h₅, h₆⟩ := And.intro (e ▸ hf P hP) (hf Q hQ)
    have hx : xc P = xc Q := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination h₅ - h₂)
    exact pt_ext hP hQ hx (mul_left_cancel₀ (pow_ne_zero 3 hu)
      (by linear_combination h₆ - h₃ - γ.u ^ 2 * γ.s * hx))
  have add (P Q) : f (P + Q) = f P + f Q := by
    obtain rfl | hP := eq_or_ne P 0
    · simp [f0]
    obtain rfl | hQ := eq_or_ne Q 0
    · simp [f0]
    obtain rfl | h := eq_or_ne P (-Q)
    · simp [f0, neg Q hQ]
    have h0 : P + Q ≠ 0 := mt eq_neg_iff_add_eq_zero.2 h
    obtain ⟨l, n, e₁, e₂, e₃, e₄, e₅⟩ := chord hP hQ (neg_ne_zero.2 h0) (add_neg_cancel _)
    obtain ⟨⟨p₀, p₁, p₂⟩, ⟨q₀, q₁, q₂⟩, s₀, s₁, s₂⟩ :=
      And.intro (hf P hP) (And.intro (hf Q hQ) (hf _ (neg_ne_zero.2 h0)))
    rw [← neg_inj, ← neg _ h0]
    refine add_eq_zero_of_chord p₀ q₀ s₀ (l := γ.u * l + γ.s)
      (n := γ.u ^ 3 * n + γ.t - (γ.u * l + γ.s) * γ.r) (fun e => h (inj _ _ hP (neg_ne_zero.2 hQ)
        (neg Q hQ ▸ eq_neg_of_add_eq_zero_left e))) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [p₁, p₂, q₁, q₂, s₁, s₂, e₁, e₂, e₃]
    all_goals
      clear * - e₄ e₅ k₁ k₂ k₃ k₄
      grind
  refine ⟨.ofBijective (AddMonoidHom.mk' f add) ⟨(injective_iff_map_eq_zero _).2 fun P h =>
    of_not_not fun h0 => (hf P h0).1 h, ?_⟩, fun P h => (hf P h).2⟩
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, f0⟩
  obtain ⟨h₀, h₁, h₂⟩ := hf (.some _ _ (nonsingular_smul (γ • W) γ⁻¹ (by rwa [inv_smul_smul]))) nofun
  refine ⟨_, pt_ext h₀ nofun (h₁.trans ?_) (h₂.trans ?_)⟩ <;>
    simp only [xc, yc, VariableChange.inv_def, Units.val_inv_eq_inv_val] <;> field_simp <;> ring

lemma exists_point [(V.baseChange K).IsElliptic] {x y : R}
    (h : y ^ 2 + V.a₁ * x * y + V.a₃ * y = x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆) :
    ∃ P : (V.baseChange K).toAffine.Point, P ≠ 0 ∧ xc P = algebraMap R K x ∧
      yc P = algebraMap R K y :=
  ⟨.some _ _ (Affine.equation_iff_nonsingular.1
    (((V.toAffine.equation_iff x y).2 h).map (algebraMap R K))), nofun, rfl, rfl⟩

lemma val_lt_one (hπ : Irreducible π) {r : R} : val R K (algebraMap R K r) < 1 ↔ π ∣ r := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem, ← Ideal.mem_span_singleton,
    ← hπ.maximalIdeal_eq]
  rfl

lemma mem_val {x : K} : x ∈ (val R K).integer ↔ ∃ r, x = algebraMap R K r :=
  ⟨fun h => (IsDiscreteValuationRing.exists_lift_of_le_one h).imp fun _ => Eq.symm,
    fun ⟨_, h⟩ => h ▸ IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _⟩

variable (hπ : Irreducible π) (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄) (h₆ : π ∣ V.a₆)
include hπ h₃ h₄ h₆

variable {P Q : (V.baseChange K).toAffine.Point} (hP : P ∉ good K V) (hQ : Q ∉ good K V)
  {x₁ y₁ x₂ y₂ : R} (hx₁ : xc P = algebraMap R K x₁) (hy₁ : yc P = algebraMap R K y₁)
  (hx₂ : xc Q = algebraMap R K x₂) (hy₂ : yc Q = algebraMap R K y₂)
include hP hQ hx₁ hy₁ hx₂ hy₂

end Map
