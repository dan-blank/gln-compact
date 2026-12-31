import AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open IntermediateField

theorem continuous_monoidHom_galois_of_eventually_fixes {G E Ω : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field E]
    [Field Ω] [Algebra E Ω] (φ : G →* (Ω ≃ₐ[E] Ω)) (h : ∀ x, ∀ᶠ g in nhds (1 : G), φ g x = x) :
    Continuous φ := by
  refine continuous_of_continuousAt_one φ (continuousAt_def.2 fun N hN => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨M, hM, hN⟩ := hN
  let b := Module.finBasis E M
  have := Filter.eventually_all.2 fun i => h (b i : Ω)
  filter_upwards [this] with g hg
  apply hN
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have : (φ g).toLinearMap ∘ₗ M.val.toLinearMap = M.val.toLinearMap := b.ext fun i => hg i
  exact LinearMap.congr_fun this ⟨x, hx⟩

theorem eventually_nhds_one_algEquiv_apply_eq {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω] (x : Ω) :
    ∀ᶠ g in nhds (1 : Ω ≃ₐ[E] Ω), g x = x :=
  (stabilizer_isOpen_of_isIntegral (K := E) x).mem_nhds (MulAction.stabilizer _ x).one_mem

theorem exists_algEquiv_comp_eq_of_eq_on_base {E Ω C : Type} [Field E] [Field Ω] [Field C] [Algebra E Ω] [Normal E Ω]
    (ι ι' : Ω →+* C) (h : ∀ a, ι' (algebraMap E Ω a) = ι (algebraMap E Ω a)) :
    ∃ s : Ω ≃ₐ[E] Ω, ∀ x, ι (s x) = ι' x := by
  let : Algebra Ω C := ι.toAlgebra
  let : Algebra E C := (ι.comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ϕ : Ω →ₐ[E] C := { ι' with commutes' := h }
  exact ⟨ϕ.restrictNormal' Ω, fun x => ϕ.restrictNormal_commutes Ω x⟩

theorem exists_ringHom_extension_transcendental_eq {A Ω C : Type} [Field A] [IsAlgClosed A] [Field Ω] [Field C] [IsAlgClosed C]
    [Algebra A Ω] (t : Ω) (ht : Transcendental A t) [Algebra.IsAlgebraic A⟮t⟯ Ω]
    (ι₀ : A →+* C) (τ : C) (hτ : ∀ a, ι₀ a ≠ τ) :
    ∃ ι : Ω →+* C, (∀ a, ι (algebraMap A Ω a) = ι₀ a) ∧ ι t = τ := by
  let : Algebra A C := ι₀.toAlgebra
  have h1 : Transcendental A τ := fun h => by
    obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one A τ
      (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible h.isIntegral))
    exact hτ a ha
  let e := RatFunc.algEquivOfTranscendental t ht
  let f : A⟮t⟯ →ₐ[A] C := A⟮τ⟯.val.comp
    (e.symm.trans (RatFunc.algEquivOfTranscendental τ h1)).toAlgHom
  let : Algebra A⟮t⟯ C := f.toRingHom.toAlgebra
  let ι : Ω →ₐ[A⟮t⟯] C := IsAlgClosed.lift
  refine ⟨ι.toRingHom, fun a => ?_, ?_⟩
  · exact (ι.commutes (algebraMap A A⟮t⟯ a)).trans (f.commutes a)
  · have h2 : (e RatFunc.X : Ω) = t := RatFunc.algEquivOfTranscendental_X t ht
    have h3 := ι.commutes (e RatFunc.X)
    change ι (e RatFunc.X : Ω) = f (e RatFunc.X) at h3
    rw [h2] at h3
    refine h3.trans ?_
    simp [f]

theorem Cv_adjoin_of_transcendental {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (t : Ω) (ht : Transcendental F t)
    [h : Algebra.IsAlgebraic F⟮t⟯ Ω] : Cv F⟮t⟯ ∅ := by
  let e := RatFunc.algEquivOfTranscendental t ht
  refine ⟨fg_adjoin_of_finite (Set.finite_singleton t), ?_, ?_, h, Set.finite_empty⟩
  · have : Algebra.IsAlgebraic (Polynomial F) (RatFunc F) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial F))
    rw [← e.trdeg_eq, ← trdeg_add_eq F (Polynomial F), Polynomial.trdeg_of_isDomain, trdeg_eq_zero,
      add_zero]
  · refine eq_bot_iff.2 fun x hx => ?_
    have h1 : IsAlgebraic F (e.symm x) := (mem_algebraicClosure_iff.1 hx).algHom e.symm.toAlgHom
    by_contra h2
    refine RatFunc.transcendental_of_ne_C (e.symm x) ?_ h1
    rintro ⟨c, hc⟩
    refine h2 ⟨c, ?_⟩
    have := e.commutes c
    rw [RatFunc.algebraMap_eq_C, ← hc, e.apply_symm_apply] at this
    exact this.symm

end FinitelyGeneratedFields
end ProPGrothendieck
