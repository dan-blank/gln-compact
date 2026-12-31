import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.NodalFibres ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CuspidalExtension

theorem change_of_constants_adjoin {k k' Ω : Type} [Field k] [Field k'] [Field Ω] [Algebra k Ω] [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω] [Algebra.IsAlgebraic k k']
    [CharZero k] [IsAlgClosed Ω] {Q : Type} [Group Q] [TopologicalSpace Q] {p : ℕ} {P 𝓘} {M : IntermediateField k Ω} {C} {h : Ge M →* Q}
    (hM : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h) {t : Finset Ω} (ht : adjoin k (t : Set Ω) = M) : ∃ (C' : _) (ρ : Ge (adjoin k' (t : Set Ω)) →* Ge M),
      SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 (adjoin k' (t : Set Ω)) C' (h.comp ρ) ∧ ∀ s x, (ρ s).1 x = s.1 x := by
  obtain ⟨⟨-, hd, hb, ha, hC⟩, hc, hs, hk, ⟨x, y, hn⟩, hI⟩ := hM
  have h1 : Algebra.trdeg k Ω = 1 := by rw [← trdeg_add_eq k M (A := Ω), hd, trdeg_eq_zero, add_zero]
  have h2 : Algebra.trdeg k' Ω = 1 := by
    rw [← h1, ← trdeg_add_eq k k' (A := Ω), trdeg_eq_zero (R := k) (A := k'), zero_add]
  obtain ⟨u, hu⟩ := (trdeg_ne_zero_iff.1 (hd ▸ one_ne_zero : Algebra.trdeg k M ≠ 0)).transcendental
  have hu' : Transcendental k' (u : Ω) := fun h =>
    hu (IntermediateField.isAlgebraic_iff.2 ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') _).1 h))
  obtain ⟨h3, h4⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 (adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht u.1 u.2) hu'
  have hb' := algebraicClosure_adjoin_baseChange_eq_bot (k' := k') ht hb
  obtain ⟨r, rc, hr⟩ := exists_continuous_galois_hom_toRingEquiv_eq (L := M) (L' := adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht)
  obtain ⟨C', fC, eC⟩ := places_over_finite_set_base_change h2 (M' := adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht) ⟨t, rfl⟩ hC
  have hr1 : ∀ s x, r s x = s x := fun s x => DFunLike.congr_fun (hr s) x
  let M' := adjoin k' (t : Set Ω)
  let ρ : Ge M' →* Ge M := (r.comp (Ge M').subtype).codRestrict (Ge M) fun s =>
    (mem_Ge_iff_fixes_algebraic₂ _).2 fun x hx => by
      show r s.1 x = x
      rw [hr1]; exact (mem_Ge_iff_fixes_algebraic₂ s.1).1 s.2 x ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') x).2 hx)
  have ρc : Continuous ρ := (rc.comp continuous_subtype_val).subtype_mk _
  have ρe : ∀ s x, (ρ s).1 x = s.1 x := fun s x => hr1 _ _
  let ι0 : Ge M →* (Ω ≃ₐ[M'] Ω) := MonoidHom.mk'
    (fun s => { s.1.toRingEquiv with commutes' := fun c => fixes_adjoin_baseChange_of_mem_Ge ht s.1 s.2 c.1 c.2 }) fun _ _ => rfl
  have ι0c : Continuous ι0 := continuous_of_continuousAt_one ι0 fun W hW => by
    rw [map_one] at hW
    obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 hW
    have hN : {σ : Ω ≃ₐ[M] Ω | ∀ x ∈ S, σ x = x} ∈ nhds (1 : Ω ≃ₐ[M] Ω) := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun σ h => h⟩
    rw [Filter.mem_map]
    exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hN) fun s hs => hS _ hs
  let ι1 : Ge M →* Ge M' := ι0.codRestrict (Ge M') fun s =>
    (mem_Ge_iff_fixes_algebraic₂ _).2 fun x hx => (mem_Ge_iff_fixes_algebraic₂ s.1).1 s.2 x ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') x).1 hx)
  have ι1c : Continuous ι1 := ι0c.subtype_mk _
  have e1 : ∀ s, ι1 (ρ s) = s := fun s => Subtype.ext (AlgEquiv.ext fun x => hr1 _ _)
  have e2 : ∀ s, ρ (ι1 s) = s := fun s => Subtype.ext (AlgEquiv.ext fun x => hr1 _ _)
  have nu : ∀ P s, s ∈ NuS M' C' P ↔ ρ s ∈ NuS M C P := fun P s =>
    ⟨map_mem_nuS_of_base_change P (fun V a b => ⟨(pl_base_change_iff V).1 a, mt (eC V a).2 b⟩) ρ ρc ρe, fun o => e1 s ▸
      map_mem_nuS_of_base_change P (fun V a b => ⟨(pl_base_change_iff V).2 a, mt (eC V ((pl_base_change_iff V).2 a)).1 b⟩) ι1 ι1c (fun _ _ => rfl) o⟩
  refine ⟨C', ρ, ⟨⟨⟨t, rfl⟩, h3, hb', h4, fC⟩, hc.comp ρc, fun q => ?_, SetLike.ext fun s => ?_, ⟨ι1 x, ι1 y, fun o => hn ?_⟩, ?_⟩, ρe⟩
  · obtain ⟨s, rfl⟩ := hs q
    exact ⟨ι1 s, by rw [MonoidHom.comp_apply, e2]⟩
  · rw [nu, ← hk]; rfl
  · simpa only [map_mul, map_inv, e2] using (nu _ _).1 o
  · rw [hI]
    refine Set.ext fun H => exists_congr fun V => and_congr (pl_base_change_iff V).symm (iff_of_eq (congrArg (H = ·) (Set.ext fun q =>
      ⟨fun ⟨s, a, b⟩ => ⟨ι1 s, a, (congrArg h (e2 s)).trans b⟩, fun ⟨s, a, b⟩ => ⟨ρ s, fun z o => ?_, b⟩⟩)))
    rw [ρe]; exact a z o

theorem f0_res {K Ω κ : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field κ] (ι : Ω →+* κ) (σ : κ ≃+* κ)
    (h : ∀ a : K, σ (ι (algebraMap K Ω a)) = ι (algebraMap K Ω a)) : ∃ τ : Ω ≃ₐ[K] Ω, ∀ y, ι (τ y) = σ (ι y) := by
  let _ : Algebra Ω κ := ι.toAlgebra
  let _ : Algebra K κ := (ι.comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let s : κ ≃ₐ[K] κ := { σ with commutes' := h }
  exact ⟨s.restrictNormal Ω, fun y => s.restrictNormal_commutes Ω y⟩

end ProPGrothendieck.AbsoluteGenusZero
