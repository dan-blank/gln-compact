import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B Multiplicative
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {R : ValuationSubring F} (pt : IsSpecialFibrePoint₂ p v R)
include pt
theorem valuation_lt_one_of_val_lt_one {x : F} (h : v x < 1) : R.valuation x < 1 := (valuation_lt_one_iff_eq_zero_or_inv_notMem₂₄ R x).2 (by
  by_cases o : x = 0
  · exact .inl o
  · exact .inr fun m => absurd (pt.1 _ m) (not_le.2 (by rw [map_inv₀]; exact (one_lt_inv₀ (v.pos o)).2 h)))
theorem norm_lt_one_of_valuation_const_lt_one {c : Qb p} (h : R.valuation (algebraMap _ F c) < 1) : ‖c‖ < 1 := by
  by_contra o
  have c0 : c ≠ 0 := fun z => o (by rw [z, norm_zero]; exact one_pos)
  rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₂₄ R _).1 h with z | z
  · exact c0 ((_root_.map_eq_zero _).1 z)
  · exact z (by rw [← map_inv₀]; exact pt.2.2.1 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 o)))
theorem val_eq_one_and_mem_of_valuation_sub_one_lt {h : F} (hW : R.valuation (h - 1) < 1) : v h = 1 ∧ h ∈ R := by
  have q : R.valuation h = 1 := by
    have := Valuation.map_add_eq_of_lt_right (v := R.valuation) (x := h - 1) (y := 1) (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  have h0 : h ≠ 0 := fun z => by rw [z, map_zero] at q; exact zero_ne_one q
  have a := pt.1 h ((R.valuation_le_one_iff _).1 q.le)
  have b := pt.1 h⁻¹ ((R.valuation_le_one_iff _).1 (by rw [map_inv₀, q, inv_one]))
  rw [map_inv₀] at b
  exact ⟨le_antisymm a ((inv_le_one₀ (v.pos h0)).1 b), (R.valuation_le_one_iff _).1 q.le⟩
end
theorem padicHom_surjective_of_isUnit {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (τ : G →* Multiplicative ℤ_[p]) (c : Continuous τ) {d : G} (u : IsUnit (τ d).toAdd) : Function.Surjective τ := by
  have cl : IsClosed (Set.range τ) := (isCompact_range c).isClosed
  have all : ∀ x : ℤ_[p], ofAdd (x * (τ d).toAdd) ∈ Set.range τ := fun x =>
    PadicInt.denseRange_natCast.induction_on x (cl.preimage (continuous_ofAdd.comp (continuous_id.mul continuous_const))) fun n => ⟨d ^ n, by
      rw [map_pow]; exact toAdd.injective (by simp)⟩
  obtain ⟨w, hw⟩ := u
  intro t
  have := all (toAdd t * (w⁻¹ : ℤ_[p]ˣ))
  rwa [← hw, mul_assoc, Units.inv_mul, mul_one] at this
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s : F}
  {sA : s ∈ W.A} {φ : W.A →+* (Qb p)⟦X⟧}
theorem exists_eq_coeff_zero_add_parameter_mul (dk : IsDiscParameter₂ v D L W s) (H : dmH v D L W s sA φ) (s0 : s ≠ 0) (a : W.A) : ∃ a' : W.A, a.1 = algebraMap _ _ (coeff 0 (φ a)) + s * a'.1 ∧ φ a = C (coeff 0 (φ a)) + X * φ a' := by
  obtain ⟨b, a', m', q⟩ := layerCount_sp dk s0 a.2
  have bA : algebraMap _ F b ∈ W.A := by
    have := sub_mem a.2 (mul_mem sA m')
    rwa [q, add_sub_cancel_right] at this
  have e : a = ⟨_, bA⟩ + ⟨s, sA⟩ * ⟨a', m'⟩ := Subtype.ext q
  have pe : φ a = C b + X * φ ⟨a', m'⟩ := (congrArg φ e).trans (by rw [map_add, map_mul, H.x, H.c ⟨_, bA⟩ b rfl])
  have cb : coeff 0 (φ a) = b := by rw [pe]; simp
  exact ⟨⟨a', m'⟩, by rw [cb]; exact q, by rw [cb]; exact pe⟩
end
end ProPGrothendieck.CurveTowers.W
