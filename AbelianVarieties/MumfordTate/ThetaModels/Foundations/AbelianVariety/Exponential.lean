import AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.Multiplication

section

section
open Abc.Galois
namespace Abc.AbelianVariety

open Filter Topology CategoryTheory AlgebraicGeometry Abc.AbelianVariety.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : AlgNumberField} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {A : Variety F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure HolomorphicAtOrigin (u : E → ValuedPoint A σ) : Prop where
  zero : u 0 = 0
  hol : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).toSchemeHom ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z =>
      sectionValue (u z).toSchemeHom V s) 0

theorem holomorphic_of_isExp {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ ValuedPoint A σ}
    (h : IsExponential t u) : HolomorphicAtOrigin u :=
  ⟨u.map_zero, fun W s hs => have := (h.hol W s).1.mem_nhds hs
    ⟨this, (h.hol W s).2.differentiableAt this⟩⟩

theorem HolomorphicAtOrigin.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E →
    ValuedPoint A σ}
    (h : HolomorphicAtOrigin u) (L : E' →L[ℂ] E) : HolomorphicAtOrigin fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.hol W s hs).1,
      DifferentiableAt.comp (g := fun z => sectionValue (u z).toSchemeHom W s) 0
        (L.map_zero ▸ (h.hol W s hs).2)
        L.differentiableAt⟩⟩

section
variable (C : EtaleChart A n)

noncomputable def EtaleChart.coordinate (l : Fin n) : C.S :=
  algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def EtaleChart.coordinateSection (l : Fin n) : Γ(A.X.left, C.U) :=
  (C.sec (C.coordinate l)).choose

theorem EtaleChart.eval_parameter {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    sectionValue (Affine.specOfHom w ≫ Complex.underlying C.θ) C.U (C.coordinateSection l) = w
      (C.coordinate l) :=
  ((eval_section_comp_ringHom C.le w).2 _).trans (congrArg w (C.sec (C.coordinate l)).choose_spec)

theorem EtaleChart.one_eq {R : Type} [CommRing R] [Algebra F R] :
    (1 : Complex.specOver F R ⟶ A.X) = Complex.specOverMap ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [Complex.specOverMap_comp, Category.assoc, ← C.one, MonObj.comp_one]

theorem EtaleChart.zero_mor (σ : F →+* ℂ) :
    (0 : ValuedPoint A σ).toSchemeHom = Affine.specOfHom (σ.comp C.o.toRingHom) ≫ Complex.underlying
    C.θ :=
  letI := σ.toAlgebra
  congrArg Complex.underlying C.one_eq

theorem EtaleChart.origin_mem_iff :
    ⊤ ≤ (0 : ValuedPoint A σ).toSchemeHom ⁻¹ᵁ V ↔
    ⊤ ≤ (Affine.specOfHom C.o.toRingHom ≫ Complex.underlying C.θ) ⁻¹ᵁ V := by
  rw [C.zero_mor]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := exists_eval_section_eq_div _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [Affine.specOfHom_comp, Category.assoc] using (eval_section_comp_ringHom h σ).1

theorem EtaleChart.exists_lift {u : E → ValuedPoint A σ} (h : HolomorphicAtOrigin u) :
    ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0,
      (u x).toSchemeHom = Affine.specOfHom (Z x) ≫ Complex.underlying C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).toSchemeHom ⁻¹ᵁ C.U →
        (u x).toSchemeHom = Affine.specOfHom w ≫ Complex.underlying C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).toSchemeHom ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ :=
        Affine.exists_specOfHom_of_range_subset (Complex.underlying C.θ) (u x).toSchemeHom (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := Complex.exists_algHom_of_underlying_eq C.θ (P := (u x).toOverHom) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).toSchemeHom ⁻¹ᵁ C.U :=
    h.zero ▸ C.zero_mor σ ▸ (eval_section_comp_ringHom C.le _).1
  have h3 := (h.hol _ 0 h0).1.mono h2
  refine ⟨Z, Affine.eq_of_specOfHom_comp_openImmersion (Complex.underlying C.θ)
    ((h2 0 h0).symm.trans (h.zero ▸ C.zero_mor σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.hol _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (eval_section_comp_ringHom C.le _).2])

theorem EtaleChart.exists_jacobian {I : Type} [Fintype I]
    (h0 : ⊤ ≤ (Affine.specOfHom C.o.toRingHom ≫ Complex.underlying C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → ValuedPoint A σ), HolomorphicAtOrigin u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => sectionValue (u z).toSchemeHom C.U (C.coordinateSection l)) L 0 ∧
        HasFDerivAt (fun z i => sectionValue (u z).toSchemeHom V (t i)) M 0 ∧ ∀ v,
          M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => exists_fderiv_eval_section_eq_sum (fun a =>
    differential_combination_of_isStandardEtale (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, z1, z2, z3⟩ := C.exists_lift h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((z2 (C.coordinate l)).hasFDerivAt).congr_of_eventuallyEq
    (z3.mono fun x hx => by simp only [hx, EtaleChart.eval_parameter]), hasFDerivAt_pi.2 fun i =>
    ((differentiableAt_eval_section _ z2 (by
      simpa only [z0, Affine.specOfHom_comp,
        Category.assoc] using (eval_section_comp_ringHom h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (z3.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 z1 z2, mulVec, dotProduct, EtaleChart.coordinate]

theorem EtaleChart.exists_isExp (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ ValuedPoint A σ, IsExponential C.coordinateSection u ∧
    DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ ValuedPoint A σ)
      (L : E →L[ℂ] Fin n → ℂ), HolomorphicAtOrigin w → HasFDerivAt (fun z l =>
        sectionValue (w z).toSchemeHom C.U (C.coordinateSection l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, eo⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = Complex.specOverMap o ≫ C.θ := eo ▸ C.one_eq
  obtain ⟨e₀, a1, a2, a3⟩ := exists_analytic_chart_of_isStandardEtale (n := n) o
  have b0 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have b1 : e₀.symm 0 = o := by rw [← b0, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3⟩ : ∃ e : OpenPartialHomeomorph (Complex.specOver F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (Complex.specOverMap w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = Complex.specOverMap (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (Complex.isOpenEmbedding_complexPoints C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (Complex.isOpenEmbedding_complexPoints C.θ), fun _ =>
        rfl⟩
  have an : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : Complex.specOver F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      Complex.specOverMap (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (Complex.specOverMap (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      Complex.exists_fraction_near_point C.θ h (congrArg Complex.underlying (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((hZ (g (C.coordinate l))).div ((hZ f).pow (k (C.coordinate l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.coordinate l)))).congr ?_
    filter_upwards [(hZ f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsAnalyticChart e := ⟨e1, by rw [ho, e2, b0], by
    simp only [e3, Complex.mul_specOverMap_comp]
    refine an _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← Complex.mul_specOverMap_comp, Prod.fst_zero, Prod.snd_zero, b1, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := Complex.compactSpace_complexPoints (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := Complex.exists_analytic_chart_complexPoints A
  obtain ⟨u, u1, u2, u3, ⟨k, k1, k2, k3⟩, u4⟩ := exists_exp_of_compact_group hc hd
  have dk : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [k2]; exact (a3 a).differentiableAt)
      k3.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ Complex.underlying (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ Complex.underlying (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => sectionValue (Complex.underlying (u x).toMul) W s) z :=
          fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := Complex.exists_affine_chart_at_point (u z).toMul
    have ev1 : ∀ᶠ x in 𝓝 0, Complex.underlying (u (z + x)).toMul = Affine.specOfHom
      (productMap w (e₀.symm (k x))).toRingHom ≫
        Complex.underlying ((Complex.specOverMap includeLeft ≫ κ) *
          (Complex.specOverMap includeRight ≫ C.θ)) := k1.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, e3, Complex.mul_specOverMap_comp]; rfl
    obtain ⟨q1, q2⟩ :=
      differentiableAt_eval_section (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (dk b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← ev1.self_of_nhds, add_zero]; exact hz) s
    have tz : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tz.eventually (ev1.and q1)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ q2)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tz.eventually ev1).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (sectionValue · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, u2, u3,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : ValuedPoint A σ => ⊤ ≤ P.toSchemeHom ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.zero_mor σ ▸ (eval_section_comp_ringHom C.le _).1)
  · refine (k3.add_const fun l => o (C.coordinate l)).congr_of_eventuallyEq ?_
    filter_upwards [k1, (k2 ▸ k3.continuousAt.tendsto :).eventually
      (b0 ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [e3] at h1
    refine (congrArg (fun P => sectionValue (Complex.underlying P) C.U (C.coordinateSection l))
      h1).trans ((C.eval_parameter _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, z1, z2, z3⟩ := C.exists_lift hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, z1 x⟩
    have z4 : ∀ᶠ x in 𝓝 0, (w x).toOverHom = Complex.specOverMap (Z' x) ≫ C.θ :=
      z3.mono fun x hx => Over.OverMorphism.ext hx
    have z5 : Z' 0 = o := eo ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (z4.mono fun x hx => hx.symm) ?_
      rw [ho, ← z5]
      exact ((Complex.continuous_specOverMap_comp C.θ).tendsto _).comp
        (Complex.tendsto_algHom_iff.2 fun a => (z2 a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.coordinate l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [z3, z4] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, EtaleChart.eval_parameter]
      rfl

end

theorem isUnit_det_of_mulVec_eq {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem isExp_lattice_conjugate_factor {t : Fin (varietyDimension A) →
    Γ(A.X.left, V)} {u : (Fin (varietyDimension A) → ℂ) →+ ValuedPoint A σ}
    (h : IsExponential t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (varietyDimension A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (varietyDimension A) → ℂ) →+ ValuedPoint A τ, IsExponential t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ ValuedPoint A σ)
      (M : E →L[ℂ] Fin (varietyDimension A) → ℂ), HolomorphicAtOrigin w → HasFDerivAt (fun z i =>
        sectionValue (w z).toSchemeHom V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := nonempty_etaleChart_dim A
  have h0 := C.origin_mem_iff.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.exists_jacobian h0 t
  obtain ⟨L, M, l1, l2, l3⟩ := hc σ _ u (holomorphic_of_isExp h)
  obtain rfl := h.deriv.unique l2
  obtain ⟨c1, c2⟩ := isUnit_det_of_mulVec_eq l3
  obtain ⟨u₀, -, k2, k3, k4⟩ := C.exists_isExp σ
  have e := k4 _ u L (holomorphic_of_isExp h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((l3 _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (l3 _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (k3.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (l3 v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.exists_isExp τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, m2, m3⟩ := hc τ _ _ ((holomorphic_of_isExp v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l =>
      sectionValue (v z).toSchemeHom C.U (C.coordinateSection l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.hol W s).1.preimage N.continuous,
        (v1.hol W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.origin_mem_iff.2 h0, m2.congr_fderiv (ContinuousLinearMap.ext
        fun x => ?_)⟩
    rw [m3, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, m2, m3⟩ := hc σ _ w hw
    rw [k4 E w L' hw m1, e, hM.unique m2, c2, m3, (inv σ _).1]

end Abc.AbelianVariety

end

namespace Abc.AbelianVariety

open Filter Topology CategoryTheory AlgebraicGeometry Limits Abc.AbelianVariety.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem nonempty_expChart : TangentChartExists := fun _ X => by
  obtain ⟨C⟩ := nonempty_etaleChart_dim X
  exact ⟨⟨C.U, C.coordinateSection, fun σ => (C.exists_isExp σ).imp fun _ h => h.1⟩⟩

theorem exp_ker_isLattice : ExponentialLattice :=
  fun _ _ _ _ _ _ h => (isExp_lattice_conjugate_factor h).1

end Abc.AbelianVariety

section
open Abc.Galois
namespace Abc.AbelianVariety

open NumberField
variable {K : AlgNumberField} [NumberField K]

theorem multiplication_surjective_card_ker : MultiplicationIsogeny := by
  exact multiplicationIsogeny_of_exponential nonempty_expChart exp_ker_isLattice

end Abc.AbelianVariety

end

end
