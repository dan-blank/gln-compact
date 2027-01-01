import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.NonvanishingAtPoint
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ProjectiveEmbedding.TensorPowerBasePointFree
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.FiniteOfProper
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.CompleteLinearSystem
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianDenseOpenAvoidingTranslates
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.DualNumberSectionVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.ExtensionalityDualNumberSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.PullbackIsoOfSameMorphism
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp_dualNumber


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra~schemeHomOverComp~schemeHomOverComp_coe GoodReductionJacobian AlgebraicGeometry.Polarisation"

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (j n : ℕ) (hj : 2 ≤ j) (hjn : j + 1 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (P aε : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f)
    (haε : aε.1 = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P.1))
    (H : ∀ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P.1) s = 0 →
        Scheme.Modules.pullbackSection P.1 s = 0) :
    L.IsInStabilizer (𝓛₀.tensorPow j) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
      (letI := L.pointGroup (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))); P * aε⁻¹) := by
  let grp : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  let grpε : Group (SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f) := L.pointGroup (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
  have hcomm : ∀ z w : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, z * w = w * z := fun z w => hc.mul_comm _ z w
  have hcommε : ∀ z w : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f, z * w = w * z := fun z w => hc.mul_comm _ z w
  have : IsIntegral A := hA.isIntegral_of_field
  have : IsProper f := hA.proper
  have hoι : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap,
      Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hιid : Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫ 𝟙 (Spec (CommRingCat.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) := Category.comp_id _

  let cst : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f :=
    fun z => schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) hιid z
  have cst_coe : ∀ z, (cst z).1 = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫ z.1 := fun z => rfl
  have cst_mul : ∀ z w, cst (z * w) = cst z * cst w := fun z w =>
    L.mul_natural (𝟙 (Spec (CommRingCat.of k))) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) hιid z w
  have cst_one : cst 1 = 1 := L.one_natural (𝟙 (Spec (CommRingCat.of k))) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) hιid
  have cst_inv : ∀ z, cst z⁻¹ = (cst z)⁻¹ := fun z =>
    eq_inv_of_mul_eq_one_left (by rw [← cst_mul, inv_mul_cancel, cst_one])

  let a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f :=
    ⟨Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P.1, by rw [Category.assoc, P.2, hoι]⟩
  have ha : a.1 = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P.1 := rfl
  have haε' : aε = cst a := Subtype.ext (by rw [cst_coe, haε])

  obtain ⟨θ, u₀, hu₀f, hθ⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_pullbackSection_ne_zero_of_finrank_pos k f 𝓛₀ h𝓛₀ hpos

  obtain ⟨N₀, σ, V, hV, hfr⟩ :=
    AlgebraicGeometry.Polarisation.exists_isFrameOn_iSup_eq_top_of_iso_tensorPow_of_finrank_pos
      k f L hc hA 𝓛₀ h𝓛₀ hpos j hj (𝓛₀.tensorPow j) (Iso.refl _)
  have hInv : Scheme.Modules.IsInvertible (𝓛₀.tensorPow j) := h𝓛₀.tensorPow_monoidalV2 j
  have hfin := AlgebraicGeometry.Scheme.Modules.IsInvertible.finite_sections_of_isProper k f (𝓛₀.tensorPow j) hInv
  have hne : Nonempty A := by
    obtain ⟨x, -⟩ := (hA.connectedFibres ⟨⊥, Ideal.isPrime_bot⟩).nonempty
    exact ⟨x⟩
  obtain ⟨N, 𝔓, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_projPresentation_isSectionBasis_of_finite_sections_of_forall_exists_isFrameOn
      k f hne (𝓛₀.tensorPow j) hInv hfin (fun x => by
        have hx : x ∈ (iSup V : A.Opens) := by rw [hV]; trivial
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact ⟨σ i, V i, hi, hfr i⟩)

  let u₀' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := ⟨u₀, hu₀f⟩
  let u : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := a⁻¹ * u₀'
  have hau : a * u = u₀' := mul_inv_cancel_left a u₀'

  have hZ : IsClosed ((Scheme.Modules.zeroSchemeIdeal θ).support : Set ↥A) :=
    (Scheme.Modules.zeroSchemeIdeal θ).support.isClosed
  have hu₀Z : u₀'.1.base (IsLocalRing.closedPoint k) ∉ ((Scheme.Modules.zeroSchemeIdeal θ).support : Set ↥A) :=
    fun h => hθ ((h𝓛₀.pullbackSection_eq_zero_iff_mem_support_monoidalV2 θ u₀).mpr h)
  obtain ⟨U, hUd, hUx⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_opens_dense_forall_mul_pow_inv_mul_pow_inv_notMem
      k f L hc hA _ hZ u₀' hu₀Z (a ^ (j + 1)) u j (n - j - 1) (by omega)

  have hagree : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      y.1.base (IsLocalRing.closedPoint k) ∈ U →
        (cst (y * a⁻¹) * P).1 ≫ 𝔓.toProj = (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) ≫ (y.1 ≫ 𝔓.toProj) := by
    intro y hyU
    have hpt : a * ((y * a⁻¹) ^ j)⁻¹ * (u ^ (n - j - 1))⁻¹ = a ^ (j + 1) * (y ^ j)⁻¹ * (u ^ (n - j - 1))⁻¹ := by
      rw [(show Commute y a⁻¹ from hcomm y a⁻¹).mul_pow, mul_inv_rev, inv_pow, inv_inv, ← mul_assoc a, ← pow_succ']
    have h := AlgebraicGeometry.Polarisation.mul_comp_toProj_eq_const_dualNumber_of_forall_pullbackSection_eq_zero_imp_of_ne_zero
      k f L hc hA 𝓛₀ h𝓛₀ j n hjn 𝓝 e 𝔓 P a ha H θ (y * a⁻¹) u (cst (y * a⁻¹)) (cst_coe _)
      (by rw [hau]; exact hθ)
      (by rw [hpt]; exact fun h0 => hUx y hyU ((h𝓛₀.pullbackSection_eq_zero_iff_mem_support_monoidalV2 θ _).mp h0))
    rw [inv_mul_cancel_right] at h
    exact h

  have : IsSeparated (ProjSpace.π k N) := by unfold ProjSpace.π; infer_instance
  have hm : L.mulRight (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (P * aε⁻¹) ≫ 𝔓.toProj = pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) ≫ 𝔓.toProj := by
    refine AlgebraicGeometry.Scheme.Hom.eq_of_forall_section_comp_eq_of_dense_of_dualNumber k f
      (L.mulRight (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (P * aε⁻¹) ≫ 𝔓.toProj) (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) ≫ 𝔓.toProj) (ProjSpace.π k N) ?_ U hUd ?_
    · simp only [Category.assoc, 𝔓.toProj_π, RelativeGroupLaw.mulRight_over, pullback.condition]
    · intro y hy hyU T hT1 hT2
      have hT : T ≫ (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) := by
        rw [← Category.assoc, hT2, Category.id_comp]
      have e1 : schemeHomOverComp T hT (L.fstPoint (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))) = cst ⟨y, hy⟩ :=
        Subtype.ext (by rw [schemeHomOverComp_coe, RelativeGroupLaw.fstPoint_coe, hT1, cst_coe])
      have e2 : schemeHomOverComp T hT (L.sndPoint (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (P * aε⁻¹)) = P * aε⁻¹ :=
        Subtype.ext (by rw [schemeHomOverComp_coe, RelativeGroupLaw.sndPoint_coe, ← Category.assoc, hT2, Category.id_comp])
      have hmul : T ≫ L.mulRight (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (P * aε⁻¹) = (cst ⟨y, hy⟩ * (P * aε⁻¹)).1 := by
        have nat := congrArg Subtype.val
          (L.mul_natural (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) T hT (L.fstPoint (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))) (L.sndPoint (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (P * aε⁻¹)))
        rw [schemeHomOverComp_coe, e1, e2] at nat
        exact nat
      have hv : cst ⟨y, hy⟩ * (P * aε⁻¹) = cst (⟨y, hy⟩ * a⁻¹) * P := by
        rw [haε', ← cst_inv, hcommε P, ← mul_assoc, ← cst_mul]
      rw [← Category.assoc, hmul, hv, hagree ⟨y, hy⟩ hyU, ← Category.assoc T, hT1, Category.assoc]

  obtain ⟨iso⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.nonempty_pullback_iso_pullback_of_comp_toProj_eq 𝔓 _ _ hm
  exact Scheme.Modules.LocallyIsoOver.of_iso _ iso
end S_AlgebraicGeometry_Polarisation_isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp_dualNumber
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.Polarisation.isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp_dualNumber
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (j n : ℕ) (hj : 2 ≤ j) (hjn : j + 1 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (P aε : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f)
    (haε : aε.1 = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P.1))
    (H : ∀ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P.1) s = 0 →
        Scheme.Modules.pullbackSection P.1 s = 0) :
    L.IsInStabilizer (𝓛₀.tensorPow j) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
      (letI := L.pointGroup (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))); P * aε⁻¹) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp_dualNumber.solution
end
