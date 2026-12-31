import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.FieldOfConstants
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.NodalFibres ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CuspidalExtension

theorem exists_embedding_padicAlgCl_finite_subextension (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] :
    ∃ (ι : Ω →+* PadicAlgCl p) (L : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] L ∧ ∀ a, ι (algebraMap K Ω a) ∈ L := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  let ι : Ω →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  obtain ⟨b, hb⟩ := fg_top ℚ K
  let f : K →+* PadicAlgCl p := ι.toRingHom.comp (algebraMap K Ω)
  have : Finite (f '' b) := (b.finite_toSet.image f).to_subtype
  exact ⟨ι, adjoin ℚ_[p] (f '' b), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun a =>
    (adjoin_image_adjoin (algebraMap ℚ ℚ_[p]) f (fun c => by simp) (b : Set K)).le (subset_adjoin _ _ ⟨a, hb.ge trivial, rfl⟩)⟩

theorem action_over_larger_constants {K Ω Ω' L κ F P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] [Field L] [CharZero L] [Field κ] [Algebra L κ] [Algebra.IsAlgebraic L κ]
    [Field F] [Algebra L F] [Algebra κ F] [IsScalarTower L κ F] [IsAlgClosed F] [Group P] [TopologicalSpace P] [Group E] {p : ℕ} {𝓘} (j : P →* E) (π : E →* (Ω ≃ₐ[K] Ω))
    (inj : Function.Injective j) (ex : ∀ e, π e = 1 → ∃ q, j q = e) {M : IntermediateField K Ω'} [Algebra.IsAlgebraic M Ω'] (θ : Ω →ₐ[K] Ω') (h : Ge M →* P) (i : (Ω' ≃ₐ[M] Ω') →* E)
    (hj : ∀ s, j (h s) = i s.1) (hθ : ∀ s y, θ (π (i s) y) = s (θ y)) (ι : Ω →+* κ) (J : Ω' →+* F) (hJ : ∀ c, J (θ c) = algebraMap κ F (ι c)) (t : Finset F)
    (le : ∀ z ∈ M, J z ∈ adjoin L (t : Set F)) (cv : Cv (adjoin L (t : Set F)) ∅) (r : Ge (adjoin κ (t : Set F)) →* Ge M) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z)) {C}
    (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 _ C (h.comp r)) : IsHyperbolicCurveOuterAction p {p} 𝓘 fun (σ : κ ≃ₐ[L] κ) c => ∃ e, (∀ y, ι (π e y) = σ (ι y)) ∧ ∀ x, j (c x) = e * j x * e⁻¹ := by
  have : IsAlgClosure M Ω' := ⟨‹_›, ‹_›⟩
  have key : ∀ s : F ≃ₐ[adjoin L (t : Set F)] F, ∃ s₀ : Ω' ≃ₐ[M] Ω', (∀ z, J (s₀ z) = s (J z)) ∧ ∀ u v, (∀ z, v.1 (s z) = s (u.1 z)) →
      j (h (r v)) = i s₀ * j (h (r u)) * (i s₀)⁻¹ := fun s => by
    obtain ⟨s₀, h₀⟩ := f0_res (K := M) J s.toRingEquiv fun a => s.commutes ⟨_, le _ a.2⟩
    refine ⟨s₀, h₀, fun u v w => ?_⟩
    rw [hj, hj, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg i (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => J.injective ?_))
    simp only [AlgEquiv.mul_apply, hr, h₀]
    exact w _
  obtain ⟨C₂, l, mc₂, hl⟩ := exists_mc_descent_smaller_constants rfl mc cv fun g u v w o => inj (by
    obtain ⟨s₀, -, a⟩ := key g
    have o' : h (r u) = 1 := o
    exact (a u v w).trans (by rw [o', map_one, mul_one, mul_inv_cancel]))
  refine ⟨F, _, inferInstance, inferInstance, _, C₂, IsScalarTower.toAlgHom L _ F, _, mc₂, fun s σ c a ⟨e, b, d⟩ => ?_⟩
  obtain ⟨s₀, h₀, h₁⟩ := key s
  have e₂ : π (i s₀) = π e := AlgEquiv.ext fun y => ι.injective ((algebraMap _ F).injective (by
    rw [b, ← hJ, hθ, h₀, hJ]
    exact (a _).symm))
  obtain ⟨q, hq⟩ := ex (i s₀ * e⁻¹) (by rw [map_mul, map_inv, e₂, mul_inv_cancel])
  refine ⟨q, fun u v w => inj ((h₁ (l u) (l v) fun z => ?_).trans ?_)⟩
  · rw [hl, hl, w]
    exact congrArg (fun x => s (u.1 x)) (s.symm_apply_apply z)
  · rw [map_mul, map_mul, map_inv, d, hq]
    simp only [MonoidHom.comp_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

end ProPGrothendieck.AbsoluteGenusZero
