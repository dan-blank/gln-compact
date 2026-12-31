import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part10
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part23
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.FrobeniusConjugationImage
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.CenterOfPlace
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.DiscLocalRing

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField Filter Topology Module
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine FixesMaxProPUnramifiedExtension)
theorem exists_unramified_basis_of_Hc (p : ℕ) [Fact p.Prime] {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CharZero k] (hk : ∀ c : k, IsAlgebraic ℤ c) [IsAlgClosed F] {M : IntermediateField k F} (cv : Cv M ∅) :
    ∃ (g : ℕ) (x : Fin g ⊕ Fin g → Ge M) (f : Fin g ⊕ Fin g → (F ≃ₐ[M] F) →ₜ* Multiplicative ℤ_[p]), (∀ i W (s : F ≃ₐ[M] F), IsPlaceTrivialOnConstants k W → FinitelyGeneratedFields.In W s → f i s = 1) ∧ ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)), ∀ u, l u = ∑ i, l (x i) * zC p (f i u.1).toAdd := by
  classical
  have := cv.2.2.2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, m, tr, a⟩ := exists_transcendental_over_algebraicClosure M cv.2.1
  have : Algebra.IsAlgebraic k⟮t⟯ F := isAlgebraic_intermediateField_of_algebraMap_mem (A := (algebraicClosure k F)⟮t⟯) _ fun a => (adjoin_simple_le_iff (F := algebraicClosure k F) (K := k⟮t⟯.toSubfield.toIntermediateField fun c =>
    let ⟨d, e⟩ := exists_algebraMap_eq_of_isAlgebraic₅ (mem_algebraicClosure_iff.1 c.2); show c.1 ∈ _ from e ▸ k⟮t⟯.algebraMap_mem d)).2 (mem_adjoin_simple_self _ t) a.2
  replace tr : Transcendental k t := fun o => tr (o.tower_top _)
  obtain ⟨A, tA, rfl⟩ : ∃ A : Finset F, t ∈ A ∧ adjoin k (A : Set F) = M := cv.1.elim fun A e => ⟨insert t A, by simp, le_antisymm
    (adjoin_le_iff.2 (by simpa [Set.insert_subset_iff, m] using adjoin_le_iff.1 e.le)) (e.ge.trans (adjoin.mono _ _ _ fun _ o => by simp [Finset.mem_coe.1 o]))⟩
  obtain ⟨_, _, _, _, -⟩ := exists_genus_of_adjoin_finset t tr A _ rfl m
  generalize hM : adjoin k (A : Set F) = M at *
  have d : Algebra.trdeg k F = 1 := (hs_tr M).symm.trans cv.2.1
  obtain ⟨L, _, _, _, _, aA, aL⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra L M) (_ : Algebra L F) (_ : IsScalarTower L M F), (∀ y ∈ A, ∃ c : L, algebraMap L F c = y) ∧ ∀ s : F →+* F, (∀ y ∈ A, s y = y) → ∀ a, s (algebraMap L F a) = algebraMap L F a :=
    ⟨Subfield.closure (Subtype.val ⁻¹' (A : Set F) : Set M), _, _, _, inferInstance, fun y o => ⟨⟨⟨y, hM.le (subset_adjoin _ _ o)⟩, Subfield.subset_closure o⟩, rfl⟩,
      fun s h a => (Subfield.closure_le (t := RingHom.eqLocusField (s.comp (algebraMap M F)) (algebraMap M F))).2 (fun y o => h _ o) a.2⟩
  have : CharZero L := (algebraMap L F).charZero
  obtain ⟨t, rfl⟩ := aA t tA
  have et := IsScalarTower.algebraMap_apply L M F t
  have : Algebra.IsAlgebraic L M := ⟨fun y => (isAlgebraic_algebraMap_iff (algebraMap M F).injective).1 (mem_algebraicClosure_iff.1 ((adjoin_le_iff (T := (algebraicClosure L F).toSubfield.toIntermediateField fun c =>
    mem_algebraicClosure_iff.2 (((hk c).algHom (algebraMap k F).toIntAlgHom).extendScalars (RingHom.injective_int _)))).2 (fun y o => (aA y o).elim fun c e => e ▸ (algebraicClosure L F).algebraMap_mem c) (hM.ge y.2)))⟩
  have : IsAlgClosure M F := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure L F := ⟨inferInstance, .trans L M F⟩
  have : Normal L (IsScalarTower.toAlgHom L M F).fieldRange := normal_iff_forall_map_le'.2 fun s => by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨⟨_, (adjoin_le_iff (T := (M.toSubfield.comap s.toRingEquiv.toRingHom).toIntermediateField fun c => (exists_algebraMap_eq_ringHom_algebraMap hk s.toRingEquiv.toRingHom c).elim fun d e => show s _ ∈ M from (show _ = s _ from e) ▸ M.algebraMap_mem d)).2
      (fun y o => (aA y o).elim fun c e => show s y ∈ M by rw [← e, s.commutes, IsScalarTower.algebraMap_apply L M]; exact Subtype.prop _) (hM.ge y.2)⟩, rfl⟩
  have : Normal L M := .of_algEquiv (h := this) (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom L M F)).symm
  let C : FunctionFieldGaloisData := { k := k, M := M, Ω := F, L := L, kp := fun γ c => (exists_algebraMap_eq_ringHom_algebraMap hk γ.toRingEquiv.toRingHom c).imp fun _ => Eq.symm }
  obtain ⟨⟨V, v⟩, n⟩ : ∃ V : {V : ValuationSubring M // Set.range (algebraMap k M) ⊆ V.toSubring}, algebraMap L M t ∉ V.1 := not_forall.1 fun h => tr (by
    have i : IsIntegral _ (algebraMap L M t) := iInf_valuationSubring_superset.le (Subring.mem_iInf.2 h)
    rw [show Set.range (algebraMap k M) = (algebraMap k M).range from rfl, Subring.closure_eq] at i
    exact et ▸ (isAlgebraic_iff.1 ((i.map_of_comp_eq (algebraMap k M).rangeRestrictFieldEquiv.symm.toRingHom (.id M) (RingHom.ext fun y => (congrArg Subtype.val ((algebraMap k M).rangeRestrictFieldEquiv.apply_symm_apply y) :))).isAlgebraic) :))
  obtain ⟨g, x, f, f0, f1, f2, f3⟩ := mu_action_eq_cy_mul_mu_single (p := p) C t ⟨V, fun c => v ⟨c, rfl⟩, fun e => n (e ▸ trivial)⟩ n
  have pl : ∀ W, IsPlaceTrivialOnConstants k W → ∀ s : F ≃ₐ[M] F, FinitelyGeneratedFields.In W s → ∃ V : Place k M, Ine V W s := fun W w s i => ⟨⟨W.comap (algebraMap M F), fun c => w.2 _ (isAlgebraic_algebraMap c), fun e => w.1 (top_unique fun y _ => by
    obtain ⟨q, q1, q2⟩ := Algebra.IsIntegral.isIntegral (R := M) y
    exact (IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral W y from ⟨q.map ((algebraMap M F).codRestrict W fun a => e.ge (trivial : a ∈ ⊤)), q1.map _, by rw [Polynomial.eval₂_map]; exact q2⟩)).elim fun v u => u ▸ v.2)⟩,
    rfl, fun y => ((MarkedLine.stabilizes_iff_inertia d w ⟨s, algEquiv_mem_geometric_group s⟩).2 i y).symm⟩
  let ι : C.H →* Ge M := (MonoidHom.id _).codRestrict _ algEquiv_mem_geometric_group
  have ci : Continuous ι := continuous_id.subtype_mk _
  replace f2 : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)), ∀ u, l (ι u) = ∑ i, l (ι (x i)) * zC p (f i u).toAdd := fun l o => f2 (.mk' (fun u => ofAdd (l (ι u))) fun a b => (congrArg l (map_mul ..)).trans (o.2.1 ..)) (o.1.comp ci)
    fun δ i => o.2.2 _ (Subgroup.mem_sInf.2 fun U u => i (U.comap ι) (u.1.comap ι) (u.2.1.preimage ci) (by rw [Subgroup.index_comap_of_surjective _ fun s => ⟨s.1, rfl⟩]; exact u.2.2.1) fun V O y _ e =>
      have w : IsPlaceTrivialOnConstants k O := ⟨fun q => V.2.2 (e.1.symm.trans (by rw [q]; rfl)), fun a b => (exists_algebraMap_eq_of_isAlgebraic₅ b).elim fun c q => q ▸ e.1.ge (V.2.1 c)⟩
      u.2.2.2 O w id _ ((MarkedLine.stabilizes_iff_inertia d w (ι y)).1 fun a => (e.2 a).symm))
  exact ⟨g, _, f, fun i W s w o => (pl W w s o).elim fun V => f1 i V W s, fun l o u => f2 l o u.1⟩
section
variable {p : ℕ} [Fact p.Prime] {K Ω Ω' Γ : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Group Γ] [TopologicalSpace Γ] [Pf Γ]
  {r : ℕ} {C : Fin r → IntermediateField Ω Ω'} {π : Γ →* Ω ≃ₐ[K] Ω} {σ : Γ →* Equiv.Perm (Fin r)} {a : Γ → Fin r → RingAut Ω'} {ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)}
variable (cπ : Continuous π) (oπ : IsOpen (π.range : Set (Ω ≃ₐ[K] Ω))) (h : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (sy : ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e))
include cπ oπ h sy
theorem exists_compatible_conjugation_action {R : Γ → Prop} (k : ∀ᶠ e in 𝓝 1, R e) : ∃ Z : Finset Ω', ∀ s : Ω' ≃+* Ω', (∀ y ∈ Z, s y = y) → ∃ e, R e ∧ (∀ c, s (algebraMap Ω Ω' c) = algebraMap Ω Ω' (π e c)) ∧
    ∀ i l (u v : Ge (C i)), (∀ y, v.1 (s y) = s (u.1 y)) → (ρ e l i).1 v = (l i).1 u := by
  classical
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := isProfiniteGroup_galoisGroup K Ω
  choose A hA using fun i => (h i).1.1
  have o : ∀ i, ∀ z ∈ C i, ∀ᶠ e in 𝓝 1, σ e i = i ∧ a e i z = z := fun i z m => ((h i).2 z m).1.mem_nhds ⟨by simp, by simpa [eq_comm] using ((h i).2 z m).2 1 1⟩
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := interior _) isOpen_interior (mem_interior_iff_mem_nhds.2 (k.and (eventually_all.2 fun i => (o i 0 (zero_mem _)).and ((A i).eventually_all.2 fun z m => o i z ((hA i).le (subset_adjoin _ _ m))))))
  have := W.toSubgroup.quotient_finite_of_isOpen W.isOpen
  have := π.range.quotient_finite_of_isOpen oπ
  have : (W.toSubgroup.map π).FiniteIndex := ⟨by
    rw [Subgroup.index_map]; exact mul_ne_zero (ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero_of_finite (Subgroup.index_dvd_of_le le_sup_left)) Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨E, _, m⟩ := (krullTopology_mem_nhds_one_iff ..).1 (((W.toSubgroup.map π).isOpen_of_isClosed_of_finiteIndex (W.isClosed.isCompact.image cπ).isClosed).mem_nhds (one_mem _))
  have : NumberField E := .of_module_finite K E
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  refine ⟨insert (algebraMap Ω Ω' b.gen) (Finset.univ.biUnion A), fun s f => ?_⟩
  choose g e using exists_algebraMap_eq_ringHom_algebraMap (k := Ω) (isAlgebraic_int_of_algebraic_closure K) (s : Ω' →+* Ω')
  replace e : ∀ c, algebraMap Ω Ω' (g c) = s (algebraMap Ω Ω' c) := e
  have j := (algebraMap Ω Ω').injective
  let g₁ : Ω →+* Ω := ⟨⟨⟨g, j (by simp [e])⟩, fun _ _ => j (by simp [e])⟩, j (by simp [e]), fun _ _ => j (by simp [e])⟩
  have q : ∀ y : E, g y = y := DFunLike.congr_fun (b.algHom_ext (f := (g₁.comp (algebraMap E Ω)).toRatAlgHom) (g := (algebraMap E Ω).toRatAlgHom) (j ((e _).trans (f _ (by simp)))))
  obtain ⟨γ, u, v⟩ := m (show AlgEquiv.ofBijective ⟨g₁, fun y => q (algebraMap K E y)⟩ (Algebra.IsAlgebraic.algHom_bijective _) ∈ E.fixingSubgroup from fun y => q y)
  replace e : ∀ c, s (algebraMap Ω Ω' c) = algebraMap Ω Ω' (π γ c) := fun c => (e c).symm.trans (congrArg _ (DFunLike.congr_fun v c).symm)
  obtain ⟨u0, u1⟩ := interior_subset (w u)
  refine ⟨γ, u0, e, fun i => ?_⟩
  obtain ⟨⟨u1, -⟩, u2⟩ := u1 i
  have y := sy γ i
  rw [u1] at y
  let t : Ge (C i) := ⟨.ofRingEquiv (f := (a γ i).trans s.symm) fun z => s.symm_apply_eq.2 ((adjoin_le_iff (T := (RingHom.eqLocusField (a γ i : Ω' →+* Ω') s).toIntermediateField fun c => (y.1 c).trans (e c).symm)).2
    (fun z m => (u2 z m).2.trans (f z (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, m⟩))).symm) ((hA i).ge z.2)), algEquiv_mem_geometric_group _⟩
  have ht : ∀ z, a γ i z = s (t.1 z) := fun z => (s.apply_symm_apply _).symm
  have cj : ∀ (l : Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))) u, l.1 (t * u * t⁻¹) = l.1 u := fun l u => by
    have := (mem_hasTopPowerWeightCofinally_of_mem_span l.2).2.1
    linear_combination this t u - this (t * u * t⁻¹) t - congrArg l.1 (inv_mul_cancel_right (t * u) t).symm
  exact fun l u v o => (y.2.2 l (t⁻¹ * u * t) v fun z => by simp [ht, o]).trans ((cj ..).symm.trans (congrArg _ (by group)))
end
end ProPGrothendieck.MotivicMarkedExtensions.X
