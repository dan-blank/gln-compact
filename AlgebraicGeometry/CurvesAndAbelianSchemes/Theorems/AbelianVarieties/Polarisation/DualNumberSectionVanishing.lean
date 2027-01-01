import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.SectionVanishingLinearForm
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ProjectiveEmbedding.SectionFromTranslates
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianTranslationEqMul
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.PointsWithSameVanishing
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_comp_toProj_eq_const_of_forall_pullbackSection_eq_zero_imp


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_comp_toProj_eq_const_of_forall_pullbackSection_eq_zero_imp.AlgebraicGeometry Opposite HomogeneousLocalization"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.resLE_comp_ι IsOpenImmersion.lift Spec.map_inj Proj.opensRange_awayι Scheme.Hom Scheme.Hom.appLE_comp_appLE Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Spec.map_surjective Scheme.Hom.appTop Scheme.Hom.comp_appLE IsOpenImmersion Proj Spec.map_injective isAffineOpen_top Spec.map_id Proj.basicOpen Spec_closedPoint IsAffineOpen Scheme.Modules Scheme.Opens Proj.iSup_basicOpen_eq_top Scheme.Hom.comp_preimage IsOpenImmersion.lift_fac toSpecΓ Scheme.preimage_eq_top_of_closedPoint_mem Scheme.Hom.appLE Scheme.ΓSpecIso Scheme.Hom.coe_opensRange Scheme.Modules.ProjPresentation ProjSpace.π ProjSpace.irrelevant_le_span_X ProjSpace.X_mem_one ProjSpace.ratio ProjSpace.ratio_self ProjSpace.adjoin_range_ratio Scheme.Modules.toUnitSection Scheme.Modules.pullbackSection"
namespace HyperplaneVanishingProjEq
p2m_open "AlgebraicGeometry"

section Pres

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} {𝓝 : X.Modules}
  {N : ℕ} (𝔓 : Scheme.Modules.ProjPresentation 𝓝 f N)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
local notation "D₊" i => Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)

end Pres

end AlgebraicGeometry.HyperplaneVanishingProjEq

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.resLE_comp_ι IsOpenImmersion.lift Spec.map_inj Proj.opensRange_awayι Scheme.Hom Scheme.Hom.appLE_comp_appLE Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Spec.map_surjective Scheme.Hom.appTop Scheme.Hom.comp_appLE IsOpenImmersion Proj Spec.map_injective isAffineOpen_top Spec.map_id Proj.basicOpen Spec_closedPoint IsAffineOpen Scheme.Modules Scheme.Opens Proj.iSup_basicOpen_eq_top Scheme.Hom.comp_preimage IsOpenImmersion.lift_fac toSpecΓ Scheme.preimage_eq_top_of_closedPoint_mem Scheme.Hom.appLE Scheme.ΓSpecIso Scheme.Hom.coe_opensRange"
namespace HyperplaneVanishingDualNumber
p2m_open "AlgebraicGeometry"

scoped instance dualNumber_isLocalRing (k : Type u) [Field k] : IsLocalRing (DualNumber k) := TrivSqZeroExt.isLocalRing

attribute [local instance] FermatProofs.S_AlgebraicGeometry_Polarisation_exists_hom_forall_pullbackSection_eq_zero_iff_and_forall_dualNumber_of_finComb_eq_one.ProductOfTranslatedSections.instIsLocalHomCarrierOfTrivSqZeroExtRingHomHomOfHomFstHom

end AlgebraicGeometry.HyperplaneVanishingDualNumber
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_comp_toProj_eq_const_of_forall_pullbackSection_eq_zero_imp.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_comp_toProj_eq_const_of_forall_pullbackSection_eq_zero_imp.AlgebraicGeometry.HyperplaneVanishingDualNumber"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_comp_toProj_eq_const_of_forall_pullbackSection_eq_zero_imp.AlgebraicGeometry"

attribute [local instance] FermatProofs.S_AlgebraicGeometry_Polarisation_exists_hom_forall_pullbackSection_eq_zero_iff_and_forall_dualNumber_of_finComb_eq_one.ProductOfTranslatedSections.instIsLocalHomCarrierOfTrivSqZeroExtRingHomHomOfHomFstHom
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_comp_toProj_eq_of_forall_pullbackSection_eq_zero_imp.AlgebraicGeometry.HyperplaneVanishingProjEq (algHomOfFac exists_chart exists_fac exists_unitHom_app_eq ofHom_algHomOfFac pullbackSection_eq_zero_iff_sum_eq_zero sum_test_mul)
open AlgebraicGeometry.HyperplaneVanishingProjEq AlgebraicGeometry.HyperplaneVanishingDualNumber in
theorem _root_.AlgebraicGeometry.Scheme.Modules.ProjPresentation.comp_toProj_eq_const_of_forall_pullbackSection_eq_zero_imp
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (𝓝 : X.Modules)
    {N : ℕ} (𝔓 : Scheme.Modules.ProjPresentation 𝓝 f N)
    (P : Spec (CommRingCat.of (DualNumber k)) ⟶ X)
    (hP : P ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
    (hincl : ∀ s : 𝟙_ X.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P) s = 0 →
        Scheme.Modules.pullbackSection P s = 0) :
    P ≫ 𝔓.toProj = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
      ((Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P) ≫ 𝔓.toProj) := by
  classical

  have hoι : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap,
      Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have ha' : (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    rw [Category.assoc, hP, hoι, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

  have hpt : ∀ y : Spec (CommRingCat.of k), y = IsLocalRing.closedPoint k := fun y => Subsingleton.elim _ _
  obtain ⟨i, haU⟩ := exists_chart 𝔓 (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P) _ hpt
  have hPU : (⊤ : (Spec (CommRingCat.of (DualNumber k))).Opens) ≤
      P ⁻¹ᵁ (𝔓.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)) := by
    have hmem : P.base (IsLocalRing.closedPoint (DualNumber k)) ∈
        𝔓.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i) := by
      have h := haU (Set.mem_univ (IsLocalRing.closedPoint k))
      rw [← Spec_closedPoint (f := CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)]
      exact h
    rw [Scheme.preimage_eq_top_of_closedPoint_mem P hmem]
  obtain ⟨φa, hφa⟩ := exists_fac 𝔓 (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P) i haU
  obtain ⟨φP, hφP⟩ := exists_fac 𝔓 P i hPU

  set a : Fin (N + 1) → k := fun l => φa.hom (ProjSpace.ratio k N i l) with ha
  set b : Fin (N + 1) → DualNumber k := fun l => φP.hom (ProjSpace.ratio k N i l) with hb
  have hai : a i = 1 := by simp only [ha, ProjSpace.ratio_self, map_one]
  have hbi : b i = 1 := by simp only [hb, ProjSpace.ratio_self, map_one]

  have key : ∀ l, b l = algebraMap k (DualNumber k) (a l) := by
    intro l
    set c : Fin (N + 1) → k := fun j => (if j = l then (1 : k) else 0) - a l * (if j = i then 1 else 0) with hc
    obtain ⟨s, hs⟩ := exists_unitHom_app_eq 𝓝
      (∑ j, ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (c j))) • 𝔓.σ j)
    have hsa : Scheme.Modules.pullbackSection (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P) s = 0 := by
      rw [pullbackSection_eq_zero_iff_sum_eq_zero 𝔓 _ ha' i haU φa hφa c s hs]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hc]
      rw [sum_test_mul]
      change a l - a l * a i = 0
      rw [hai, mul_one, sub_self]
    have hsP := (pullbackSection_eq_zero_iff_sum_eq_zero 𝔓 P hP i hPU φP hφP c s hs).mp (hincl s hsa)
    have hcj : ∀ j, algebraMap k (DualNumber k) (c j) =
        (if j = l then (1 : DualNumber k) else 0) - algebraMap k (DualNumber k) (a l) * (if j = i then 1 else 0) := by
      intro j; simp only [hc]; split_ifs <;> simp
    simp only [hcj] at hsP
    rw [sum_test_mul] at hsP
    change b l - algebraMap k (DualNumber k) (a l) * b i = 0 at hsP
    rw [hbi, mul_one] at hsP
    exact sub_eq_zero.mp hsP

  have hψ : algHomOfFac 𝔓 P hP i φP hφP =
      (Algebra.ofId k (DualNumber k)).comp
        (algHomOfFac 𝔓 (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P) ha' i φa hφa) := by
    refine AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio k N i) ?_
    rintro _ ⟨l, rfl⟩
    change b l = algebraMap k (DualNumber k) (a l)
    exact key l
  have hφ : φP = φa ≫ CommRingCat.ofHom (algebraMap k (DualNumber k)) := by
    have h1 := congrArg (fun ψ : _ →ₐ[k] DualNumber k => CommRingCat.ofHom ψ.toRingHom) hψ
    simp only [ofHom_algHomOfFac] at h1
    rw [h1]
    rfl
  rw [hφP, hφ, Spec.map_comp, Category.assoc, ← hφa, Category.assoc]
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_comp_toProj_eq_const_of_forall_pullbackSection_eq_zero_imp
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_mul_comp_toProj_eq_const_dualNumber_of_forall_pullbackSection_eq_zero_imp_of_ne_zero


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DualNumberProjConstancy

universe u

section families
variable {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}

def cExp (j m : ℕ) : Fin (m + 2) → ℕ := Fin.cons j (fun _ => 1)

theorem sum_cExp (j m : ℕ) : ∑ i, cExp j m i = j + 1 + m := by
  unfold cExp
  rw [Fin.sum_cons, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  omega

noncomputable def pFam (L : RelativeGroupLaw k f) (x u : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (j m : ℕ) :
    Fin (m + 2) → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f :=
  letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  Fin.cons x (Fin.cons ((x ^ j)⁻¹ * (u ^ m)⁻¹) (fun _ => u))

theorem finComb_pFam (L : RelativeGroupLaw k f) (x u : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (j m : ℕ) :
    L.finComb (𝟙 (Spec (CommRingCat.of k))) (pFam L x u j m) (cExp j m) = L.one (𝟙 (Spec (CommRingCat.of k))) := by
  let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  unfold RelativeGroupLaw.finComb pFam cExp
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, pow_one, List.ofFn_const, List.prod_replicate]
  show x ^ j * ((x ^ j)⁻¹ * (u ^ m)⁻¹ * u ^ m) = 1
  group

noncomputable def secFam (𝓛₀ : A.Modules) (j m : ℕ) (η : 𝟙_ A.Modules ⟶ 𝓛₀.tensorPow j) (θ : 𝟙_ A.Modules ⟶ 𝓛₀) :
    ∀ i : Fin (m + 2), (𝟙_ A.Modules ⟶ 𝓛₀.tensorPow (cExp j m i)) :=
  Fin.cons (α := fun i => (𝟙_ A.Modules ⟶ 𝓛₀.tensorPow (cExp j m i))) η
    (fun _ => θ ≫ (Scheme.Modules.tensorPowOneIso 𝓛₀).inv)

end families

end DualNumberProjConstancy

theorem _root_.AlgebraicGeometry.Polarisation.mul_comp_toProj_eq_const_dualNumber_of_forall_pullbackSection_eq_zero_imp_of_ne_zero
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (j n : ℕ) (hjn : j + 1 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    {N : ℕ} (𝔓 : Scheme.Modules.ProjPresentation (𝓛₀.tensorPow j) f N)
    (P : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f)
    (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (ha : a.1 = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P.1)
    (H : ∀ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P.1) s = 0 →
        Scheme.Modules.pullbackSection P.1 s = 0)
    (θ : 𝟙_ A.Modules ⟶ 𝓛₀) (x u : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (xε : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f)
    (hxε : xε.1 = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫ x.1)
    (hu : Scheme.Modules.pullbackSection
      (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); a * u).1 θ ≠ 0)
    (hx : Scheme.Modules.pullbackSection
      (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); a * (x ^ j)⁻¹ * (u ^ (n - j - 1))⁻¹).1 θ ≠ 0) :
    (letI := L.pointGroup (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))); xε * P).1 ≫ 𝔓.toProj =
      Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
        ((letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); x * a).1 ≫ 𝔓.toProj) := by
  let grp : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  let grpε : Group (SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f) := L.pointGroup (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))

  obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
  have hm : j + 1 + m - j - 1 = m := by omega
  rw [hm] at hx
  have hoι : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap,
      Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hcst1 : ∀ z : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      GoodReductionJacobian.schemeHomOverComp (𝟙 (Spec (CommRingCat.of k))) (Category.comp_id _) z = z :=
    fun z => Subtype.ext (Category.id_comp _)
  have hxεcst : GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (Category.comp_id _) x = xε :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, hxε])

  have hQbase : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ (xε * P).1 = (x * a).1 := by
    have e1 : GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) hoι xε = x :=
      Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, hxε, ← Category.assoc, hoι, Category.id_comp])
    have e2 : GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) hoι P = a :=
      Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ha])
    have nat := congrArg Subtype.val (L.mul_natural (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (𝟙 (Spec (CommRingCat.of k))) (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) hoι xε P)
    rw [GoodReductionJacobian.schemeHomOverComp_coe, e1, e2] at nat
    exact nat

  have hincl : ∀ η : 𝟙_ A.Modules ⟶ 𝓛₀.tensorPow j,
      Scheme.Modules.pullbackSection (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ (xε * P).1) η = 0 →
        Scheme.Modules.pullbackSection (xε * P).1 η = 0 := by
    intro η hη
    rw [hQbase] at hη

    obtain ⟨s, hsa, hsb⟩ :=
      AlgebraicGeometry.Polarisation.exists_hom_forall_pullbackSection_eq_zero_iff_and_forall_dualNumber_of_finComb_eq_one
        k f L hc hA 𝓛₀ h𝓛₀ (DualNumberProjConstancy.cExp j m) (DualNumberProjConstancy.pFam L x u j m) (DualNumberProjConstancy.finComb_pFam L x u j m)
        (DualNumberProjConstancy.secFam 𝓛₀ j m η θ) 𝓝 (e ≪≫ eqToIso (congrArg 𝓛₀.tensorPow (DualNumberProjConstancy.sum_cExp j m).symm))

    have hfirst : Scheme.Modules.pullbackSection (a.1 ≫ L.translate x) η = 0 := by
      rw [L.comp_translate_eq_mul (𝟙 (Spec (CommRingCat.of k))) a x, hcst1,
        show L.mul _ a x = x * a from hc.mul_comm _ a x]
      exact hη
    have hsa0 : Scheme.Modules.pullbackSection a.1 s = 0 := (hsa a.1 a.2).mpr ⟨0, hfirst⟩

    have hPs : Scheme.Modules.pullbackSection P.1 s = 0 := H s (by rw [← ha]; exact hsa0)

    have hθ₁ : ∀ z : Spec (CommRingCat.of k) ⟶ A,
        Scheme.Modules.pullbackSection z (θ ≫ (Scheme.Modules.tensorPowOneIso 𝓛₀).inv) = 0 ↔
          Scheme.Modules.pullbackSection z θ = 0 :=
      fun z => FermatProofs.S_AlgebraicGeometry_Polarisation_exists_hom_forall_pullbackSection_eq_zero_iff_and_forall_dualNumber_of_finComb_eq_one.ProductOfTranslatedSections.pullbackSection_comp_eq_zero_iff z θ _
    have hunits : ∀ i : Fin (m + 2), i ≠ 0 →
        Scheme.Modules.pullbackSection ((Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P.1) ≫ L.translate (DualNumberProjConstancy.pFam L x u j m i)) (DualNumberProjConstancy.secFam 𝓛₀ j m η θ i) ≠ 0 := by
      intro i hi
      rcases Fin.eq_zero_or_eq_succ i with h0 | ⟨i', rfl⟩
      · exact absurd h0 hi
      rw [← ha, L.comp_translate_eq_mul (𝟙 (Spec (CommRingCat.of k))) a, hcst1]
      show Scheme.Modules.pullbackSection (L.mul _ a (DualNumberProjConstancy.pFam L x u j m i'.succ)).1
          (θ ≫ (Scheme.Modules.tensorPowOneIso 𝓛₀).inv) ≠ 0
      rw [Ne, hθ₁]
      rcases Fin.eq_zero_or_eq_succ i' with h0' | ⟨i'', rfl⟩
      · subst h0'
        show Scheme.Modules.pullbackSection (a * ((x ^ j)⁻¹ * (u ^ m)⁻¹)).1 θ ≠ 0
        rw [← mul_assoc]
        exact hx
      · show Scheme.Modules.pullbackSection (a * u).1 θ ≠ 0
        exact hu

    have h3 : Scheme.Modules.pullbackSection (P.1 ≫ L.translate x) η = 0 := (hsb P.1 P.2 0 hunits).mp hPs
    rw [L.comp_translate_eq_mul (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) P x, hxεcst, show L.mul _ P xε = xε * P from hc.mul_comm _ P xε] at h3
    exact h3
  have key := AlgebraicGeometry.Scheme.Modules.ProjPresentation.comp_toProj_eq_const_of_forall_pullbackSection_eq_zero_imp
    k f (𝓛₀.tensorPow j) 𝔓 (xε * P).1 (xε * P).2 hincl
  rw [hQbase] at key
  exact key
end S_AlgebraicGeometry_Polarisation_mul_comp_toProj_eq_const_dualNumber_of_forall_pullbackSection_eq_zero_imp_of_ne_zero
end FermatProofs
