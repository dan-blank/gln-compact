import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main

noncomputable section
namespace ProPGrothendieck.ModelsAndCentres
open IntermediateField Polynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L M : IntermediateField K Ω}
theorem dn_fg (h : M ≤ L) (f : L.FG) (d : Algebra.trdeg K Ω = 1) [Algebra.IsAlgebraic M Ω] : M.FG := by
  obtain ⟨t, n⟩ := (trdeg_ne_zero_iff.1 (((hs_tr M).trans d).trans_ne one_ne_zero)).transcendental
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero d K⟮t.1⟯ (trdeg_ne_zero_iff.2 ⟨⟨AdjoinSimple.gen K t.1, fun o => n (isAlgebraic_iff.2 (isAlgebraic_iff.1 o :))⟩⟩)
  have le : K⟮t.1⟯ ≤ M := adjoin_simple_le_iff.2 t.2
  obtain ⟨S, rfl⟩ := f
  have := finiteDimensional_adjoin (K := K⟮t.1⟯) (S := (S : Set Ω)) fun x _ => Algebra.IsIntegral.isIntegral x
  have l : extendScalars le ≤ adjoin K⟮t.1⟯ (S : Set Ω) := fun x m => (show adjoin K (S : Set Ω) ≤ (adjoin K⟮t.1⟯ (S : Set Ω)).restrictScalars K from adjoin_le_iff.2 (subset_adjoin K⟮t.1⟯ _)) (h m)
  have : FiniteDimensional K⟮t.1⟯ (extendScalars le) := Module.Finite.of_injective (inclusion l).toLinearMap (inclusion l).injective
  obtain ⟨T, e⟩ := intermediateField_fg_of_finiteDimensional (extendScalars le)
  replace e := congrArg (restrictScalars K) e
  rw [adjoin_adjoin_left, extendScalars_restrictScalars] at e
  exact e ▸ fg_adjoin_of_finite ((Set.finite_singleton _).union T.finite_toSet)
theorem dn_mod [Algebra.IsAlgebraic L Ω] (f : L.FG) {C : Set (ValuationSubring L)} (fc : C.Finite) : ∃ A : Finset Ω, L = adjoin K A ∧ ∀ P (V : ValuationSubring Ω), (∀ c, algebraMap K Ω c ∈ V) →
    (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → s ∈ (NuS L C P).map (Ge L).subtype := by
  classical
  obtain ⟨S, m⟩ := f
  choose c hc using fun W : ValuationSubring L => show ∃ c, c ∈ W → W = ⊤ from (em (W = ⊤)).elim (fun e => ⟨0, fun _ => e⟩) fun e =>
    (not_forall.1 fun o => e (top_unique fun x _ => o x)).imp fun _ o => (absurd · o)
  refine ⟨S ∪ fc.toFinset.image fun W => (c W).1, le_antisymm (m.ge.trans (adjoin.mono _ _ _ Finset.subset_union_left)) (adjoin_le_iff.2 fun x o => (Finset.mem_union.1 o).elim
    (fun o => m.le (subset_adjoin _ _ o)) fun o => let ⟨W, _, e⟩ := Finset.mem_image.1 o; e ▸ (c W).2), fun P V v1 v2 s i => ?_⟩
  have f : ∀ x ∈ V, (s x - x)⁻¹ ∈ V → s x = x := fun x w u => sub_eq_zero.1 ((V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 (i x w))).resolve_right (· u))
  have al : ∀ x, IsAlgebraic K x → x ∈ V := fun x w => mem_valuationSubring_of_isIntegral_base V v1 w.isIntegral
  by_cases w : V = ⊤
  · exact (show s = 1 from AlgEquiv.ext fun x => f x (w.ge trivial) (w.ge trivial)) ▸ one_mem _
  exact ⟨⟨s, fun x => f x (al _ x.2) (al _ ((IsAlgebraic.algHom (s.restrictScalars K).toAlgHom x.2).sub x.2).inv)⟩, Subgroup.mem_sInf.2 fun U u => u.2.2.2 _ ⟨w, al⟩ (fun q => w
    (top_unique fun x _ => mem_valuationSubring_of_isIntegral_base (K := L) V (fun y => (hc (V.comap (algebraMap L Ω)) (v2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (fc.mem_toFinset.2 q))))).ge
      (ValuationSubring.mem_top y)) (Algebra.IsIntegral.isIntegral x))) _ i, rfl⟩
variable [IsAlgClosed Ω]
theorem dn_bij (t : Algebra.trdeg K Ω = 1) (θ : Ω →ₐ[K] Ω) : Function.Bijective θ := by
  have : IsAlgClosed θ.fieldRange := .of_ringEquiv _ _ (AlgEquiv.ofInjectiveField θ).toRingEquiv
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero t θ.fieldRange (((AlgEquiv.ofInjectiveField θ).trdeg_eq.symm.trans t).trans_ne one_ne_zero)
  exact ⟨θ.injective, fun y => let ⟨z, o⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := θ.fieldRange) (K := Ω)).2 y; o ▸ z.2⟩
variable [CharZero K] [Algebra.IsAlgebraic L Ω]
end ProPGrothendieck.ModelsAndCentres
