import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.EndomorphismDegree
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.DeterminedBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.TransportIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.FiniteOfProper
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_iso_of_finite


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PolarizedAutomorphismFiniteOrder

section Npow
variable {B X : Scheme.{0}} {f : X ⟶ B}

theorem npow_add (β : SchemeHomOver f f) (a b : ℕ) :
    schemeHomOverNpow β (a + b) = NeronModelInfra.schemeHomOverComp (schemeHomOverNpow β a) (schemeHomOverNpow β b) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, schemeHomOverNpow_succ, ih, schemeHomOverNpow_succ, schemeHomOverComp_assoc]

theorem npow_isIso (β : SchemeHomOver f f) [IsIso β.1] (i : ℕ) : IsIso (schemeHomOverNpow β i).1 := by
  induction i with
  | zero => rw [schemeHomOverNpow_zero, schemeHomOverId_coe]; infer_instance
  | succ i ih => rw [schemeHomOverNpow_succ, NeronModelInfra.schemeHomOverComp_coe]; exact IsIso.comp_isIso

end Npow

theorem main
    {k₀ : Type} [Field k₀] [Finite k₀]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k₀)} (hA : AbelianSchemePropertyBundle k₀ f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (hci : Scheme.Modules.ClosedImmersionBySections M f)
    (σ : SchemeHomOver f f) (hσiso : IsIso σ.1)
    (polarization_condition : ∀ s : ↥(Spec (CommRingCat.of k₀)), ∃ U : (Spec (CommRingCat.of k₀)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ.1).obj M) ≅
        (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) :
    ∃ m : ℕ, m ≠ 0 ∧ NeronModelInfra.schemeHomOverNpow σ m = NeronModelInfra.schemeHomOverId f := by
  classical
  have := hσiso
  obtain ⟨N, 𝔓, h𝔓⟩ := hci

  obtain ⟨φ⟩ := (AlgebraicGeometry.Polarisation.locIsoOnBase_iff_nonempty_iso_of_field f
    ((Scheme.Modules.pullback σ.1).obj M) M).mp polarization_condition

  have hiso : ∀ i : ℕ, Nonempty ((Scheme.Modules.pullback (schemeHomOverNpow σ i).1).obj M ≅ M) := by
    intro i
    induction i with
    | zero =>
      rw [schemeHomOverNpow_zero, schemeHomOverId_coe]
      exact ⟨(Scheme.Modules.pullbackId A).app M⟩
    | succ i ih =>
      obtain ⟨ψ⟩ := ih
      rw [schemeHomOverNpow_succ, NeronModelInfra.schemeHomOverComp_coe]
      exact ⟨((Scheme.Modules.pullbackComp (schemeHomOverNpow σ i).1 σ.1).app M).symm ≪≫
        (Scheme.Modules.pullback (schemeHomOverNpow σ i).1).mapIso φ ≪≫ ψ⟩

  have hsq1 : Spec.map (CommRingCat.ofHom (algebraMap k₀ k₀)) = 𝟙 (Spec (CommRingCat.of k₀)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have step : ∀ i : ℕ, ∃ 𝔔 : M.ProjPresentation f N,
      𝔔.toProj ≫ ProjSpace.map k₀ k₀ N = (schemeHomOverNpow σ i).1 ≫ 𝔓.toProj := by
    intro i
    have : IsIso (schemeHomOverNpow σ i).1 := npow_isIso σ i
    obtain ⟨φi⟩ := hiso i
    have sq : IsPullback (schemeHomOverNpow σ i).1 f f (Spec.map (CommRingCat.ofHom (algebraMap k₀ k₀))) := by
      rw [hsq1]
      exact IsPullback.of_horiz_isIso ⟨by rw [(schemeHomOverNpow σ i).2, Category.comp_id]⟩
    obtain ⟨𝔓', -, htoProj, -⟩ := Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback sq 𝔓
    obtain ⟨𝔔, hQto, -⟩ := Scheme.Modules.ProjPresentation.exists_of_iso 𝔓' φi
    exact ⟨𝔔, by rw [hQto, htoProj]⟩
  choose Q hQ using step

  have : IsProper f := hA.proper
  have hfin : Finite (Γ(M, ⊤)) := by
    let : Algebra k₀ Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k₀)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    let : Module k₀ Γ(M, ⊤) := Module.compHom _ (algebraMap k₀ Γ(A, ⊤))
    have := Scheme.Modules.IsInvertible.finite_sections_of_isProper k₀ f M hM
    exact Module.finite_of_finite k₀

  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (Q i).σ)
  have htp : (Q i).toProj = (Q j).toProj :=
    Scheme.Modules.ProjPresentation.toProj_eq_of_forall_sections_eq (Q i) (Q j) (fun l => congrFun hij l)
  have hcomp : (schemeHomOverNpow σ i).1 ≫ 𝔓.toProj = (schemeHomOverNpow σ j).1 ≫ 𝔓.toProj := by
    rw [← hQ i, ← hQ j, htp]
  have : Mono 𝔓.toProj := inferInstance
  have heq : (schemeHomOverNpow σ i).1 = (schemeHomOverNpow σ j).1 := (cancel_mono _).mp hcomp

  have finish : ∀ a b : ℕ, a < b → (schemeHomOverNpow σ a).1 = (schemeHomOverNpow σ b).1 →
      ∃ m : ℕ, m ≠ 0 ∧ schemeHomOverNpow σ m = schemeHomOverId f := by
    intro a b hab hval
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hab
    refine ⟨m + 1, Nat.succ_ne_zero m, ?_⟩
    have : IsIso (schemeHomOverNpow σ a).1 := npow_isIso σ a
    apply Subtype.ext
    rw [schemeHomOverId_coe]
    have h2 := hval
    rw [show a + m + 1 = a + (m + 1) by omega, npow_add, NeronModelInfra.schemeHomOverComp_coe] at h2
    rw [← cancel_epi (schemeHomOverNpow σ a).1, ← h2, Category.comp_id]
  rcases lt_or_gt_of_ne hne with h | h
  · exact finish i j h heq
  · exact finish j i h heq.symm

end PolarizedAutomorphismFiniteOrder

theorem solution
    {k₀ : Type} [Field k₀] [Finite k₀]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k₀)} (hA : AbelianSchemePropertyBundle k₀ f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (hci : Scheme.Modules.ClosedImmersionBySections M f)
    (σ : SchemeHomOver f f) (hσiso : IsIso σ.1)
    (polarization_condition : ∀ s : ↥(Spec (CommRingCat.of k₀)), ∃ U : (Spec (CommRingCat.of k₀)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ.1).obj M) ≅
        (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) :
    ∃ m : ℕ, m ≠ 0 ∧ NeronModelInfra.schemeHomOverNpow σ m = NeronModelInfra.schemeHomOverId f :=
  PolarizedAutomorphismFiniteOrder.main hA M hM hci σ hσiso polarization_condition

end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_iso_of_finite
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_iso_of_finite
    {k₀ : Type} [Field k₀] [Finite k₀]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k₀)} (hA : AbelianSchemePropertyBundle k₀ f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (hci : Scheme.Modules.ClosedImmersionBySections M f)
    (σ : SchemeHomOver f f) (hσiso : IsIso σ.1)
    (polarization_condition : ∀ s : ↥(Spec (CommRingCat.of k₀)), ∃ U : (Spec (CommRingCat.of k₀)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ.1).obj M) ≅
        (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) :
    ∃ m : ℕ, m ≠ 0 ∧ NeronModelInfra.schemeHomOverNpow σ m = NeronModelInfra.schemeHomOverId f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_iso_of_finite.solution
end
