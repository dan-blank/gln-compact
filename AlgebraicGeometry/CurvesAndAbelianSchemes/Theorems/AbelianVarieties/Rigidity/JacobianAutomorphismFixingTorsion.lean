import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianFiniteOrderAutomorphismFixingTorsion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianIdentityOfGeometricPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianBaseChangeToField
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_isUnit_of_three_le


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra NeronSpecialFibreInfra GoodReductionJacobian

universe u

namespace SerreLemmaAbelianScheme

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
variable {k : Type u} [CommRing k] (ι : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))

theorem nsmul_val_congr (L : RelativeGroupLaw R f) {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)}
    (y : SchemeHomOver t₁ f) (h₂ : y.1 ≫ f = t₂) (n : ℕ) :
    (L.nsmul t₂ n ⟨y.1, h₂⟩).1 = (L.nsmul t₁ n y).1 := by
  have h : t₁ = t₂ := y.2.symm.trans h₂
  subst h; rfl

theorem one_val_congr (L : RelativeGroupLaw R f) {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)}
    (h : t₁ = t₂) : (L.one t₂).1 = (L.one t₁).1 := by
  subst h; rfl

theorem baseChangePointToBase_nsmul (L : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of k)) (n : ℕ) (x : SchemeHomOver t' (RelativeGroupLaw.baseChangeStr ι f)) :
    RelativeGroupLaw.baseChangePointToBase ι ((L.baseChange ι).nsmul t' n x) =
      L.nsmul _ n (RelativeGroupLaw.baseChangePointToBase ι x) := by
  induction n with
  | zero => exact RelativeGroupLaw.baseChangePointToBase_one ι L t'
  | succ n ih =>
      rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.baseChangePointToBase_mul, ih, RelativeGroupLaw.nsmul_succ]

theorem fibreRestrictAlong_schemeHomOverId :
    fibreRestrictAlong ι f f (NeronModelInfra.schemeHomOverId f) = NeronModelInfra.schemeHomOverId (pullback.snd f ι) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [fibreRestrictAlong_coe_comp_fst, NeronModelInfra.schemeHomOverId_coe, NeronModelInfra.schemeHomOverId_coe,
      Category.comp_id, Category.id_comp]
  · rw [fibreRestrictAlong_coe_comp_snd, NeronModelInfra.schemeHomOverId_coe, Category.id_comp]

theorem fibreRestrictAlong_schemeHomOverComp (σ τ : SchemeHomOver f f) :
    fibreRestrictAlong ι f f (NeronModelInfra.schemeHomOverComp σ τ) =
      NeronModelInfra.schemeHomOverComp (fibreRestrictAlong ι f f σ) (fibreRestrictAlong ι f f τ) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [fibreRestrictAlong_coe_comp_fst, NeronModelInfra.schemeHomOverComp_coe, NeronModelInfra.schemeHomOverComp_coe,
      Category.assoc, fibreRestrictAlong_coe_comp_fst, fibreRestrictAlong_coe_comp_fst_assoc]
  · rw [fibreRestrictAlong_coe_comp_snd, NeronModelInfra.schemeHomOverComp_coe, Category.assoc,
      fibreRestrictAlong_coe_comp_snd, fibreRestrictAlong_coe_comp_snd]

theorem fibreRestrictAlong_schemeHomOverNpow (σ : SchemeHomOver f f) (i : ℕ) :
    fibreRestrictAlong ι f f (NeronModelInfra.schemeHomOverNpow σ i) =
      NeronModelInfra.schemeHomOverNpow (fibreRestrictAlong ι f f σ) i := by
  induction i with
  | zero => exact fibreRestrictAlong_schemeHomOverId ι
  | succ i ih =>
      rw [NeronModelInfra.schemeHomOverNpow_succ, NeronModelInfra.schemeHomOverNpow_succ,
        fibreRestrictAlong_schemeHomOverComp, ih]

end SerreLemmaAbelianScheme

open SerreLemmaAbelianScheme in
theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) (L : RelativeGroupLaw R f)
    (n : ℕ) (hn3 : 3 ≤ n) (hn : IsUnit ((n : ℕ) : R)) (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (m : ℕ) (hm : m ≠ 0) (hord : NeronModelInfra.schemeHomOverNpow σ m = NeronModelInfra.schemeHomOverId f)
    (hfix : ∀ (k : Type u) [Field k] [IsAlgClosed k] (ι : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (x : SchemeHomOver ι f), L.IsTorsionPoint ι n x → NeronModelInfra.schemeHomOverComp x σ = x) :
    σ = NeronModelInfra.schemeHomOverId f := by
  apply Subtype.ext
  rw [NeronModelInfra.schemeHomOverId_coe]
  refine GoodReductionJacobian.AbelianSchemePropertyBundle.eq_id_of_one_comp_eq_of_forall_comp_eq_of_isAlgClosed
    hA L σ.1 σ.2 ?_ ?_
  ·
    let := L.pointGroup (𝟙 (Spec (CommRingCat.of R)))
    have h := hσ (𝟙 _) (L.one _) (L.one _)
    rw [L.one_mul] at h
    have h1 : NeronModelInfra.schemeHomOverComp (L.one (𝟙 _)) σ = L.one (𝟙 _) :=
      mul_left_cancel (a := NeronModelInfra.schemeHomOverComp (L.one (𝟙 _)) σ) (h.symm.trans (mul_one _).symm)
    simpa using congrArg Subtype.val h1
  ·
    intro k _ _ x

    set ι : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) := x ≫ f with hι

    have hA' : AbelianSchemePropertyBundle k (pullback.snd f ι) := hA.baseChange_of_field ι
    have : IsProper (pullback.snd f ι) := hA'.proper
    have : GeometricallyIntegral (pullback.snd f ι) := hA'.geometricallyIntegral
    have hc' : (L.baseChange ι).IsCommutative :=
      GoodReductionJacobian.RelativeGroupLaw.isCommutative_of_isProper_of_geometricallyIntegral (L.baseChange ι)

    have hnk : (n : k) ≠ 0 := by
      obtain ⟨ψ, -⟩ := Spec.map_surjective ι
      have := hn.map ψ.hom
      rw [map_natCast] at this
      exact this.ne_zero

    have exists_place_above₆ : fibreRestrictAlong ι f f σ = NeronModelInfra.schemeHomOverId (pullback.snd f ι) := by
      refine GoodReductionJacobian.RelativeGroupLaw.eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le
        k (pullback.snd f ι) (L.baseChange ι) hc' hA' n hn3 hnk (fibreRestrictAlong ι f f σ) ?_ m hm ?_ ?_
      ·
        intro T t y z
        apply (RelativeGroupLaw.baseChangePointEquiv ι t).injective
        show RelativeGroupLaw.baseChangePointToBase ι _ = RelativeGroupLaw.baseChangePointToBase ι _
        rw [RelativeGroupLaw.baseChangePointToBase_comp_fibreRestrictAlong, RelativeGroupLaw.baseChangePointToBase_mul,
          hσ, RelativeGroupLaw.baseChangePointToBase_mul, RelativeGroupLaw.baseChangePointToBase_comp_fibreRestrictAlong,
          RelativeGroupLaw.baseChangePointToBase_comp_fibreRestrictAlong]
      ·
        rw [← fibreRestrictAlong_schemeHomOverNpow, hord, fibreRestrictAlong_schemeHomOverId]
      ·
        intro y hy
        have hb : 𝟙 (Spec (CommRingCat.of k)) ≫ ι = ι := Category.id_comp ι
        have hw₂ : (RelativeGroupLaw.baseChangePointToBase ι y).1 ≫ f = ι :=
          (RelativeGroupLaw.baseChangePointToBase ι y).2.trans hb
        let w : SchemeHomOver ι f := ⟨(RelativeGroupLaw.baseChangePointToBase ι y).1, hw₂⟩
        have hw : L.IsTorsionPoint ι n w := by
          show L.nsmul ι n w = L.one ι
          apply Subtype.ext
          rw [nsmul_val_congr L (RelativeGroupLaw.baseChangePointToBase ι y) hw₂ n, one_val_congr L hb,
            ← baseChangePointToBase_nsmul, ← RelativeGroupLaw.baseChangePointToBase_one ι L (𝟙 _)]
          exact congrArg (fun z => (RelativeGroupLaw.baseChangePointToBase ι z).1) hy
        have hwσ : (y.1 ≫ pullback.fst f ι) ≫ σ.1 = y.1 ≫ pullback.fst f ι := by
          have := congrArg Subtype.val (hfix k ι w hw)
          simpa [w] using this
        apply Subtype.ext
        apply pullback.hom_ext
        · rw [NeronModelInfra.schemeHomOverComp_coe, Category.assoc, fibreRestrictAlong_coe_comp_fst, ← Category.assoc]
          exact hwσ
        · rw [NeronModelInfra.schemeHomOverComp_coe, Category.assoc, fibreRestrictAlong_coe_comp_snd]

    have hσ'1 : (fibreRestrictAlong ι f f σ).1 = 𝟙 _ := by
      rw [exists_place_above₆, NeronModelInfra.schemeHomOverId_coe]
    have hxι : x ≫ f = 𝟙 _ ≫ ι := by rw [hι, Category.id_comp]
    have hlift : pullback.lift x (𝟙 _) hxι ≫ pullback.fst f ι = x := pullback.lift_fst _ _ _
    calc x ≫ σ.1 = (pullback.lift x (𝟙 _) hxι ≫ pullback.fst f ι) ≫ σ.1 := by rw [hlift]
      _ = pullback.lift x (𝟙 _) hxι ≫ (fibreRestrictAlong ι f f σ).1 ≫ pullback.fst f ι := by
          rw [Category.assoc, fibreRestrictAlong_coe_comp_fst]
      _ = x := by rw [hσ'1, Category.id_comp, hlift]
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_isUnit_of_three_le
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_isUnit_of_three_le
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) (L : RelativeGroupLaw R f)
    (n : ℕ) (hn3 : 3 ≤ n) (hn : IsUnit ((n : ℕ) : R)) (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (m : ℕ) (hm : m ≠ 0) (hord : NeronModelInfra.schemeHomOverNpow σ m = NeronModelInfra.schemeHomOverId f)
    (hfix : ∀ (k : Type u) [Field k] [IsAlgClosed k] (ι : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (x : SchemeHomOver ι f), L.IsTorsionPoint ι n x → NeronModelInfra.schemeHomOverComp x σ = x) :
    σ = NeronModelInfra.schemeHomOverId f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_isUnit_of_three_le.solution
end
