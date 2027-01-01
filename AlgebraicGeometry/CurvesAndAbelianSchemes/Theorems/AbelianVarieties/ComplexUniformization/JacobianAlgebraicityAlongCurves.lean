import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.CurveFiniteOverTranscendental
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CurveModel.MorphismOfHolomorphicMap
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProperCurve.CurveModelFunctionField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannSurface.ChartedSpace
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CurveModel.HolomorphicLift
namespace FermatProofs.S_AlgebraicCurve_IsCurveOver_trdeg_eq_one


open AlgebraicCurve IntermediateField

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem solution
    (K F : Type*) [Field K] [Field F] [Algebra K F] [PerfectField K]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] :
    Algebra.trdeg K F = 1 := by

  have hex : ∃ x : F, Transcendental K x := by
    by_contra h
    push Not at h
    have : Algebra.IsAlgebraic K F := ⟨fun x => not_not.1 (h x)⟩
    have : Algebra.FormallyUnramified K F := Algebra.FormallyUnramified.of_isSeparable K F
    exact false_of_nontrivial_of_subsingleton Ω[F⁄K]
  obtain ⟨x, hx⟩ := hex
  have hfin : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F :=
    AlgebraicCurve.IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType hx
  apply le_antisymm
  ·
    have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F := Algebra.IsAlgebraic.of_finite _ F
    have : Algebra.IsAlgebraic (Algebra.adjoin K ({x} : Set F)) F :=
      (IsFractionRing.comap_isAlgebraic_iff (A := Algebra.adjoin K ({x} : Set F))
        (K := IntermediateField.adjoin K ({x} : Set F)) (C := F)).2 inferInstance
    have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({x} : Set F)
    rwa [Cardinal.mk_singleton] at h
  ·
    have hind : AlgebraicIndependent K ![x] := algebraicIndependent_iff_transcendental.2 hx
    have h := hind.lift_cardinalMk_le_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_unique] at h
    simpa using h
end S_AlgebraicCurve_IsCurveOver_trdeg_eq_one
end FermatProofs
section


open AlgebraicCurve

theorem AlgebraicCurve.IsCurveOver.trdeg_eq_one
    (K F : Type*) [Field K] [Field F] [Algebra K F] [PerfectField K]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] :
    Algebra.trdeg K F = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_IsCurveOver_trdeg_eq_one.solution
end
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_hom_curve_mapPt_eq_pointEquiv_symm_quotientMap_mapPt


open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM AlgebraicCurve Topology
open scoped Manifold ContDiff

theorem solution
    {G G' : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} {f' : G' ⟶ Spec (CommRingCat.of ℂ)}
    (L : RelativeGroupLaw ℂ f) (L' : RelativeGroupLaw ℂ f')
    (hA : AbelianSchemePropertyBundle ℂ f) (hA' : AbelianSchemePropertyBundle ℂ f') {g g' : ℕ}
    (hdim : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (hdim' : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f'.base ⁻¹' {s}) = g')
    (Λ : Submodule ℤ (Fin g → ℂ)) (Λ' : Submodule ℤ (Fin g' → ℂ))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (e' : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f' ≃ ((Fin g' → ℂ) ⧸ Λ'.toAddSubgroup))
    (hL1 : ∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀))
    (hL1' : ∃ b₀ : Module.Basis (Fin (2 * g')) ℝ (Fin g' → ℂ), Λ' = Submodule.span ℤ (Set.range b₀))
    (he : ∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f, e (L.mul (𝟙 (Spec (CommRingCat.of ℂ))) P Q) = e P + e Q)
    (he' : ∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f', e' (L'.mul (𝟙 (Spec (CommRingCat.of ℂ))) P Q) = e' P + e' Q)
    (hAN : ∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) φ)))
    (hAN' : ∀ (U : G'.Opens) (φ : Γ(G', U)),
      IsOpen {v : Fin g' → ℂ | ⊤ ≤ (e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g' → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g' → ℂ | ⊤ ≤ (e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g' → ℂ) (h : ⊤ ≤ (e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1.appLE U ⊤ h) φ)))
    (hCOV : ∀ v₀ : Fin g → ℂ,
      ∃ (U : G.Opens) (t : Fin g → Γ(G, U)) (ε : ℝ) (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
        (F : (Fin g → ℂ) → (Fin g → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) v₀)
    (hCOV' : ∀ v₀ : Fin g' → ℂ,
      ∃ (U : G'.Opens) (t : Fin g' → Γ(G', U)) (ε : ℝ) (D : (Fin g' → ℂ) ≃L[ℂ] (Fin g' → ℂ))
        (F : (Fin g' → ℂ) → (Fin g' → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g' → ℂ) (h : ⊤ ≤ (e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g' => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g' → ℂ) →L[ℂ] (Fin g' → ℂ)) v₀)
    (T : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (hT : Λ.toAddSubgroup ≤ Λ'.toAddSubgroup.comap T.toAddMonoidHom)

    {C : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of ℂ)) (ν : C ⟶ G) (hν : ν ≫ f = c)
    (hC : IsProper c ∧ SmoothOfRelativeDimension 1 c ∧ IsIntegral C) :
    ∃ (w : C ⟶ G') (hw : w ≫ f' = c),
      ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) c,
        (fun P => e'.symm ((QuotientAddGroup.map Λ.toAddSubgroup Λ'.toAddSubgroup T.toAddMonoidHom hT) (e P))) (mapPt ν hν y) = mapPt w hw y := by
  classical
  obtain ⟨hprop, hsm, hint⟩ := hC
  have := hprop; have := hsm; have := hint
  have : IsSeparated f := hA.proper.toIsSeparated
  have : IsSeparated f' := hA'.proper.toIsSeparated
  have : LocallyOfFiniteType f' := by
    have := hA'.smooth; infer_instance

  let : Algebra ℂ C.functionField := (baseToFunctionField c).toAlgebra
  obtain ⟨hco, hess, M, eM, heM, -⟩ :=
    AlgebraicGeometry.SmoothProperCurve.exists_curveModel_iso_germToFunctionField_eq_of_isAlgClosed ℂ C c
  have := hco; have := hess
  have htr : Algebra.trdeg ℂ C.functionField = 1 := AlgebraicCurve.IsCurveOver.trdeg_eq_one ℂ C.functionField
  have hTr : Algebra.Transcendental ℂ C.functionField :=
    trdeg_ne_zero_iff.1 (by rw [htr]; exact one_ne_zero)
  obtain ⟨x, hx⟩ := Algebra.transcendental_def.1 hTr
  have hfin : FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set C.functionField)) C.functionField :=
    AlgebraicCurve.IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType hx
  have hfg : ∃ x : C.functionField, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set C.functionField)) C.functionField := ⟨x, hx, hfin⟩
  obtain ⟨τ, cs, hman, hcpt, ht2, hconn, hF⟩ :=
    AlgebraicCurve.Place.exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex C.functionField hfg
  let := τ; let := cs
  have := hman; have := hcpt; have := ht2; have := hconn

  let h : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f' :=
    fun P => e'.symm ((QuotientAddGroup.map Λ.toAddSubgroup Λ'.toAddSubgroup T.toAddMonoidHom hT) (e P))
  have hνM : (eM.hom ≫ ν) ≫ f = M.toBase := by rw [Category.assoc, hν, heM]
  let wpl : Place ℂ C.functionField → {P : Spec (CommRingCat.of ℂ) ⟶ G' // P ≫ f' = 𝟙 _} :=
    fun v => h (mapPt (eM.hom ≫ ν) hνM (M.pointEquivPlace.symm v))

  have hwpl_eq : ∀ (v : Place ℂ C.functionField) (u : Fin g → ℂ),
      e (mapPt (eM.hom ≫ ν) hνM (M.pointEquivPlace.symm v)) = (u : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) →
      wpl v = e'.symm ((T u : Fin g' → ℂ) : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup) := by
    intro v u hu
    simp only [wpl, h, hu, QuotientAddGroup.map_mk]
    rfl
  have hw : ∀ (U : G'.Opens), IsAffineOpen U → ∀ (φ : Γ(G', U)),
      IsOpen {v : Place ℂ C.functionField | ⊤ ≤ (wpl v).1 ⁻¹ᵁ U} ∧
      ∃ Gf : Place ℂ C.functionField → ℂ,
        (∀ (v : Place ℂ C.functionField) (hv : ⊤ ≤ (wpl v).1 ⁻¹ᵁ U),
          Gf v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((wpl v).1.appLE U ⊤ hv) φ)) ∧
        ∀ v : Place ℂ C.functionField, ⊤ ≤ (wpl v).1 ⁻¹ᵁ U →
          DifferentiableAt ℂ (fun z : ℂ => Gf ((extChartAt 𝓘(ℂ, ℂ) v).symm z))
            (extChartAt 𝓘(ℂ, ℂ) v v) := by
    intro U' _hU' φ'
    obtain ⟨hopen', F', hF'diff, hF'val⟩ := hAN' U' φ'

    set O' : Set (Fin g' → ℂ) := {u : Fin g' → ℂ | ⊤ ≤ (e'.symm (u : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U'} with hO'

    have hloc : ∀ v : Place ℂ C.functionField, ∃ (ε : ℝ) (vl : ℂ → (Fin g → ℂ)), 0 < ε ∧
        Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ε ⊆ (extChartAt 𝓘(ℂ, ℂ) v).target ∧
        DifferentiableOn ℂ vl (Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ε) ∧
        wpl v = e'.symm ((T (vl (extChartAt 𝓘(ℂ, ℂ) v v))) : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup) ∧
        ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ε,
          wpl ((extChartAt 𝓘(ℂ, ℂ) v).symm z) = e'.symm ((T (vl z)) : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup) := by
      intro v
      obtain ⟨w₀, hw₀⟩ := QuotientAddGroup.mk_surjective (e (mapPt (eM.hom ≫ ν) hνM (M.pointEquivPlace.symm v)))
      obtain ⟨ε, vl, hε, hball, hdiff, hvl0, hlift⟩ :=
        AlgebraicCurve.CurveModel.exists_differentiableOn_lift_pointEquiv_comp_of_differentiableOn_appLE_of_isSeparated
          Λ e hL1 hAN hCOV C.functionField hfg hF M (eM.hom ≫ ν) hνM v w₀ hw₀.symm
      refine ⟨ε, vl, hε, hball, hdiff, ?_, fun z hz => hwpl_eq _ _ (hlift z hz)⟩
      rw [hvl0]; exact hwpl_eq _ _ hw₀.symm
    refine ⟨?_, ⟨fun v => if hv : ⊤ ≤ (wpl v).1 ⁻¹ᵁ U' then
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((wpl v).1.appLE U' ⊤ hv) φ') else 0, ?_, ?_⟩⟩
    ·
      rw [isOpen_iff_mem_nhds]
      intro v hv
      obtain ⟨ε, vl, hε, hball, hdiff, hv0, hz⟩ := hloc v
      have hcont : ContinuousOn (fun z => T (vl z)) (Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ε) :=
        (T.toContinuousLinearMap.continuous).comp_continuousOn hdiff.continuousOn
      have hS : IsOpen (Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ε ∩ (fun z => T (vl z)) ⁻¹' O') :=
        hcont.isOpen_inter_preimage Metric.isOpen_ball hopen'
      have hmem0 : extChartAt 𝓘(ℂ, ℂ) v v ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ε ∩ (fun z => T (vl z)) ⁻¹' O' := by
        refine ⟨Metric.mem_ball_self hε, ?_⟩
        show T (vl (extChartAt 𝓘(ℂ, ℂ) v v)) ∈ O'
        rw [hO']; show ⊤ ≤ (e'.symm _).1 ⁻¹ᵁ U'
        rw [← hv0]; exact hv
      have hn : (extChartAt 𝓘(ℂ, ℂ) v) ⁻¹' (Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ε ∩ (fun z => T (vl z)) ⁻¹' O') ∈ 𝓝 v :=
        (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (x := v)).preimage_mem_nhds (hS.mem_nhds hmem0)
      filter_upwards [hn, extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) v] with v' hv' hsrc
      obtain ⟨hb, hO⟩ := hv'
      have := hz _ hb
      rw [(extChartAt 𝓘(ℂ, ℂ) v).left_inv hsrc] at this
      show ⊤ ≤ (wpl v').1 ⁻¹ᵁ U'
      rw [this]; rw [hO'] at hO; exact hO
    · intro v hv; simp only [dite_eq_left hv]
    · intro v hv
      obtain ⟨ε, vl, hε, hball, hdiff, hv0, hz⟩ := hloc v

      have hcont : ContinuousOn (fun z => T (vl z)) (Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ε) :=
        (T.toContinuousLinearMap.continuous).comp_continuousOn hdiff.continuousOn
      have hS : IsOpen (Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ε ∩ (fun z => T (vl z)) ⁻¹' O') :=
        hcont.isOpen_inter_preimage Metric.isOpen_ball hopen'
      have hT0 : T (vl (extChartAt 𝓘(ℂ, ℂ) v v)) ∈ O' := by
        rw [hO']; show ⊤ ≤ (e'.symm _).1 ⁻¹ᵁ U'
        rw [← hv0]; exact hv
      have hmem0 : extChartAt 𝓘(ℂ, ℂ) v v ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ε ∩ (fun z => T (vl z)) ⁻¹' O' :=
        ⟨Metric.mem_ball_self hε, hT0⟩
      have heq : (fun z : ℂ => (if hv : ⊤ ≤ (wpl ((extChartAt 𝓘(ℂ, ℂ) v).symm z)).1 ⁻¹ᵁ U' then
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((wpl ((extChartAt 𝓘(ℂ, ℂ) v).symm z)).1.appLE U' ⊤ hv) φ') else 0))
          =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) v v)] (fun z => F' (T (vl z))) := by
        filter_upwards [hS.mem_nhds hmem0] with z hz'
        obtain ⟨hb, hO⟩ := hz'
        have hwz := hz z hb
        have hO2 : ⊤ ≤ (e'.symm ((T (vl z) : Fin g' → ℂ) : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U' := by
          rw [hO'] at hO; exact hO
        have hvz : ⊤ ≤ (wpl ((extChartAt 𝓘(ℂ, ℂ) v).symm z)).1 ⁻¹ᵁ U' := by rw [hwz]; exact hO2
        rw [dite_eq_left hvz]
        have key : ∀ (Q : {P : Spec (CommRingCat.of ℂ) ⟶ G' // P ≫ f' = 𝟙 _}) (hQ : ⊤ ≤ Q.1 ⁻¹ᵁ U'),
            Q = e'.symm ((T (vl z) : Fin g' → ℂ) : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup) →
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U' ⊤ hQ) φ') = F' (T (vl z)) := by
          rintro Q hQ rfl
          exact (hF'val _ hQ).symm
        exact key _ hvz hwz
      refine (Filter.EventuallyEq.differentiableAt_iff heq).2 ?_
      have h1 : DifferentiableAt ℂ F' (T (vl (extChartAt 𝓘(ℂ, ℂ) v v))) :=
        hF'diff.differentiableAt (hopen'.mem_nhds hT0)
      have h2 : DifferentiableAt ℂ vl (extChartAt 𝓘(ℂ, ℂ) v v) :=
        hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
      have h3 : DifferentiableAt ℂ (fun z => T (vl z)) (extChartAt 𝓘(ℂ, ℂ) v v) :=
        (T.toContinuousLinearMap.differentiableAt).comp _ h2
      have h4 := DifferentiableAt.comp (extChartAt 𝓘(ℂ, ℂ) v v) h1 h3
      simpa only [Function.comp_def] using h4
  obtain ⟨W, ⟨hWb, hWpt⟩, -⟩ :=
    AlgebraicCurve.CurveModel.existsUnique_hom_comp_eq_of_differentiableAt_appLE_of_isSeparated
      C.functionField hfg hF M f' wpl hw
  have hw' : (eM.inv ≫ W) ≫ f' = c := by
    rw [Category.assoc, hWb, ← heM, eM.inv_hom_id_assoc]
  refine ⟨eM.inv ≫ W, hw', ?_⟩
  intro y

  let p : {p : Spec (CommRingCat.of ℂ) ⟶ M.C // p ≫ M.toBase = 𝟙 _} :=
    ⟨y.1 ≫ eM.inv, by rw [Category.assoc, ← heM, eM.inv_hom_id_assoc]; exact y.2⟩
  have key := hWpt p
  have hp : mapPt (eM.hom ≫ ν) hνM p = mapPt ν hν y := by
    apply Subtype.ext
    simp only [mapPt_coe, p]
    simp only [Category.assoc, eM.inv_hom_id_assoc]
  have hwp : wpl (M.pointEquivPlace p) = h (mapPt ν hν y) := by
    simp only [wpl, Equiv.symm_apply_apply, hp]
  apply Subtype.ext
  rw [mapPt_coe]
  change (h (mapPt ν hν y)).1 = y.1 ≫ eM.inv ≫ W
  rw [← hwp, ← key]
  exact (Category.assoc y.1 eM.inv W).symm
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_hom_curve_mapPt_eq_pointEquiv_symm_quotientMap_mapPt
end FermatProofs
section


open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Topology

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_hom_curve_mapPt_eq_pointEquiv_symm_quotientMap_mapPt
    {G G' : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} {f' : G' ⟶ Spec (CommRingCat.of ℂ)}
    (L : RelativeGroupLaw ℂ f) (L' : RelativeGroupLaw ℂ f')
    (hA : AbelianSchemePropertyBundle ℂ f) (hA' : AbelianSchemePropertyBundle ℂ f') {g g' : ℕ}
    (hdim : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (hdim' : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f'.base ⁻¹' {s}) = g')
    (Λ : Submodule ℤ (Fin g → ℂ)) (Λ' : Submodule ℤ (Fin g' → ℂ))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (e' : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f' ≃ ((Fin g' → ℂ) ⧸ Λ'.toAddSubgroup))
    (hL1 : ∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀))
    (hL1' : ∃ b₀ : Module.Basis (Fin (2 * g')) ℝ (Fin g' → ℂ), Λ' = Submodule.span ℤ (Set.range b₀))
    (he : ∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f, e (L.mul (𝟙 (Spec (CommRingCat.of ℂ))) P Q) = e P + e Q)
    (he' : ∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f', e' (L'.mul (𝟙 (Spec (CommRingCat.of ℂ))) P Q) = e' P + e' Q)
    (hAN : ∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) φ)))
    (hAN' : ∀ (U : G'.Opens) (φ : Γ(G', U)),
      IsOpen {v : Fin g' → ℂ | ⊤ ≤ (e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g' → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g' → ℂ | ⊤ ≤ (e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g' → ℂ) (h : ⊤ ≤ (e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1.appLE U ⊤ h) φ)))
    (hCOV : ∀ v₀ : Fin g → ℂ,
      ∃ (U : G.Opens) (t : Fin g → Γ(G, U)) (ε : ℝ) (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
        (F : (Fin g → ℂ) → (Fin g → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) v₀)
    (hCOV' : ∀ v₀ : Fin g' → ℂ,
      ∃ (U : G'.Opens) (t : Fin g' → Γ(G', U)) (ε : ℝ) (D : (Fin g' → ℂ) ≃L[ℂ] (Fin g' → ℂ))
        (F : (Fin g' → ℂ) → (Fin g' → ℂ)),
        0 < ε ∧
        (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U) ∧
        (∀ (v : Fin g' → ℂ) (h : ⊤ ≤ (e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 ⁻¹ᵁ U), v ∈ Metric.ball v₀ ε →
          F v = fun i : Fin g' => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e'.symm (v : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1.appLE U ⊤ h) (t i)))) ∧
        HasFDerivAt F (D : (Fin g' → ℂ) →L[ℂ] (Fin g' → ℂ)) v₀)
    (T : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (hT : Λ.toAddSubgroup ≤ Λ'.toAddSubgroup.comap T.toAddMonoidHom)

    {C : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of ℂ)) (ν : C ⟶ G) (hν : ν ≫ f = c)
    (hC : IsProper c ∧ SmoothOfRelativeDimension 1 c ∧ IsIntegral C) :
    ∃ (w : C ⟶ G') (hw : w ≫ f' = c),
      ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) c,
        (fun P => e'.symm ((QuotientAddGroup.map Λ.toAddSubgroup Λ'.toAddSubgroup T.toAddMonoidHom hT) (e P))) (mapPt ν hν y) = mapPt w hw y := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_hom_curve_mapPt_eq_pointEquiv_symm_quotientMap_mapPt.solution
end
