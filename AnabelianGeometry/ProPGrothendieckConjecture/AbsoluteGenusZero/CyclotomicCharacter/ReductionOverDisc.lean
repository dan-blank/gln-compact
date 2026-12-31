import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.InertialTransport

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor IsPrincipalDivisorOf IsArtinSchreierCurve)
open scoped Classical IntermediateField
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n)
theorem reduction_coe_eq_residue (y : M.V i) : M.red i y = M.R i y := by
  unfold GaussModel.red
  rw [dif_pos y.2]
theorem residue_eq_zero_iff_valuation_lt_one₃ (y : M.V i) : M.R i y = 0 ↔ (M.V i).valuation y < 1 := by
  have := (M.rd i).2.1
  rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff (M.R i), isUnit_iff_ne_zero, not_not]
theorem reduction_transcendental_artinSchreier {x w : F} (hx : LiesOverGaussPoint₂ b x (M.V i)) (hw : w ∈ M.V i) (h : (M.V i).valuation (w ^ l - w - x ^ 2) < 1) :
    Transcendental κ (M.red i w) ∧ M.red i w ^ l - M.red i w = M.red i x ^ 2 := by
  have xm : x ∈ M.V i := by
    have := hx.2 0 (zero_mem _)
    rw [map_zero, sub_zero] at this
    exact (ValuationSubring.valuation_le_one_iff _ _).1 this.le
  have e : M.red i w ^ l - M.red i w = M.red i x ^ 2 := by
    have := (residue_eq_zero_iff_valuation_lt_one₃ M i (⟨w, hw⟩ ^ l - ⟨w, hw⟩ - ⟨x, xm⟩ ^ 2)).2 h
    rw [map_sub, map_sub, map_pow, map_pow, ← reduction_coe_eq_residue, ← reduction_coe_eq_residue, sub_eq_zero] at this
    exact this
  refine ⟨fun ha => ?_, e⟩
  have h1 : IsAlgebraic κ (M.red i x) := IsAlgebraic.of_pow two_pos (e ▸ (ha.pow l).sub ha)
  obtain ⟨c, hc⟩ := (M.rd i).1.2.2 _ h1
  obtain ⟨c, rfl⟩ := b.ok.2.1 c
  have cm : algebraMap Ω F c ∈ M.V i := (hx.1 _).2 c.2
  have h2 : M.R i (⟨x, xm⟩ - ⟨_, cm⟩) = 0 := by
    rw [map_sub, (M.rd i).2.2.2 c cm, hc, ← reduction_coe_eq_residue, sub_self]
  exact absurd ((residue_eq_zero_iff_valuation_lt_one₃ M i _).1 h2) (not_lt.2 (hx.2 c c.2).ge)
end
theorem adjoin_pair_generators_eq_top {κ L : Type} [Field κ] [Field L] [Algebra κ L] (x w : L) (x₀ w₀ : κ⟮x, w⟯) (hx : x₀.1 = x) (hw : w₀.1 = w) : IntermediateField.adjoin κ {x₀, w₀} = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_pair, hx, hw]
theorem pointMap_id₂ {κ L : Type} [Field κ] [Field L] [Algebra κ L] (a : κ) : ∀ v : PtL a L, H.mp a (AlgHom.id κ L) v = v := by
  rintro (_ | ⟨p, q, h⟩)
  · exact LtL_E2_E.mp_zero a _
  · exact (LtL_E2_E.mp_some a (AlgHom.id κ L) h).2
theorem apply_eq_zero_of_orbit_sum_constant {l : ℕ} [Fact l.Prime] {κ L Z W : Type} [Field κ] [Field L] [Algebra κ L] [AddCommGroup Z] [AddCommGroup W] [Module ℚ_[l] Z] [Module ℚ_[l] W] (a : κ)
    (J : PtL a L →+ Z →ₗ[ℚ_[l]] W) (z : Z) (s : L →ₐ[κ] L) (hc : ∀ P, J (ct a P) = 0) (st : ∀ u, J (H.mp a s u) z = J u z) (u : PtL a L)
    (cu : ¬ IsNonconstantPoint a (∑ i ∈ Finset.range l, H.mp a (s ^ i) u)) : J u z = 0 := by
  have pw : ∀ n : ℕ, J (H.mp a (s ^ n) u) z = J u z := by
    intro n
    induction n with
    | zero => exact congrArg (fun p => J p z) (pointMap_id₂ a u)
    | succ n ih =>
      rw [← ih, ← st (H.mp a (s ^ n) u), LtL_E2_E.mp_comp, pow_succ']
      rfl
  have h1 : J (∑ i ∈ Finset.range l, H.mp a (s ^ i) u) = 0 := by
    by_contra n
    exact cu fun h => h.elim fun P hP => n (hP ▸ hc P)
  have h2 := DFunLike.congr_fun h1 z
  rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun n _ => pw n, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ_[l], LinearMap.zero_apply] at h2
  exact (smul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem exists_artinSchreier_model_field (hl : l ≠ 2) (i₀ : Fin M.n) {x w : F} (tw : Transcendental κ (M.red i₀ w)) (eq : M.red i₀ w ^ l - M.red i₀ w = M.red i₀ x ^ 2) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (x₀ w₀ : L) (e : L →ₐ[κ] M.Fb i₀), IsArtinSchreierCurve (k := κ) l x₀ w₀ ∧ mapsCoordinatesToReductions M x w x₀ w₀ i₀ e := by
  obtain ⟨L, _, _, x₀, w₀, e₀, hg, p₀⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (x₀ w₀ : L) (e : L →ₐ[κ] M.Fb i₀),
      IntermediateField.adjoin κ {x₀, w₀} = ⊤ ∧ mapsCoordinatesToReductions M x w x₀ w₀ i₀ e :=
    ⟨κ⟮M.red i₀ x, M.red i₀ w⟯, inferInstance, inferInstance, ⟨_, IntermediateField.subset_adjoin _ _ (Or.inl rfl)⟩, ⟨_, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩,
      IntermediateField.val _, adjoin_pair_generators_eq_top _ _ _ _ rfl rfl, rfl, rfl⟩
  have tw₀ : Transcendental κ w₀ := fun h => tw (p₀.2 ▸ h.algHom e₀)
  have eq₀ : w₀ ^ l - w₀ = x₀ ^ 2 := e₀.injective (by
    show e₀ _ = e₀ _
    rw [map_sub, map_pow, map_pow, p₀.1, p₀.2, eq])
  exact ⟨L, _, _, x₀, w₀, e₀, ⟨Fact.out, hl, ((Pf.hM0 l Ω F).2 κ b).1, b.ok.1.2.1, tw₀, hg, eq₀⟩, p₀⟩
variable {M} {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R L B : Type} [NormedCommRing R] [Field L] [Algebra κ L] [NormedField B] [Algebra κ B]
  {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ} {x w : F} {x₀ w₀ : L} (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (Y : TiltedEllipticCover E B)
  {T : PicardTorsionBasis l Ω F} {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (ι : U →ₗ[ℚ_[l]] S.Z)
end
theorem exists_unit_eq_boundedHomSpace_action {l : ℕ} [Fact l.Prime] {G E : Type} [Group G] [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l G E) {σ : G} (hσ : σ ∈ C.I) : ∃ t : (End ℚ_[l] E)ˣ, t.1 = C.t σ :=
  ⟨⟨C.t σ, C.t σ⁻¹, by rw [← C.mul.2 _ hσ _ (inv_mem hσ), mul_inv_cancel, C.mul.1], by rw [← C.mul.2 _ (inv_mem hσ) _ hσ, inv_mul_cancel, C.mul.1]⟩, rfl⟩
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F L : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [Field L] [Algebra κ L] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {a : κ} {ε : ℤˣ} {k₀ k : FinitePadicSubfield l}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : Lw b a ε k} (c : Lc τ T Λ M) {x w : F} {x₀ w₀ : L}
theorem comp_inclusion_mem_lattice {j : CoverHom Λ.E c.S} (h : j ∈ InducedHomLattice c.X Λ.E) : j ∘ₗ c.ι ∈ c.lat := by
  have h1 : j ∘ₗ c.ι ∈ MapSubgroupAlongEmbedding c.X Λ.E c.ι := AddSubgroup.subset_closure ⟨j, h, rfl⟩
  unfold Lc.lat
  exact Submodule.subset_span h1
end
end ProPGrothendieck.AbsoluteGenusZero.N
