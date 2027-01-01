import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.FiniteOfProper
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geomFibreH0Finrank_pos_of_closedImmersionBySections


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geomFibreH0Finrank_pos_of_closedImmersionBySections.AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Spec Spec.map Scheme Scheme.basicOpen_zero Proj Proj.basicOpen Scheme.Modules Scheme.basicOpen_one Proj.iSup_basicOpen_eq_top Scheme.ΓSpecIso Scheme.Modules.geomFibreH0Finrank PolarisedAbelianScheme Scheme.Modules.IsInvertible Scheme.Modules.ProjPresentation Scheme.Modules.ClosedImmersionBySections ProjSpace.irrelevant_le_span_X Scheme.Modules.IsInvertible.finite_sections_of_isProper Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Γ empty basicOpen_zero basicOpen Modules Opens basicOpen_one ΓSpecIso" end Scheme end AlgebraicGeometry
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme" in

theorem AlgebraicGeometry.Scheme.one_ne_zero_of_mem {X : Scheme.{0}} {U : X.Opens} {x : X} (hx : x ∈ U) :
    (1 : Γ(X, U)) ≠ 0 := by
  intro h
  have hU : U = ⊥ := by rw [← Scheme.basicOpen_one (X := X) (U := U), h, Scheme.basicOpen_zero]
  rw [hU] at hx
  exact hx

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Spec Spec.map Scheme Scheme.basicOpen_zero Proj Proj.basicOpen Scheme.Modules Scheme.basicOpen_one Proj.iSup_basicOpen_eq_top Scheme.ΓSpecIso" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Γ empty basicOpen_zero basicOpen Modules Opens basicOpen_one ΓSpecIso" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback" namespace ProjPresentation p2m_export "AlgebraicGeometry.Scheme.Modules.ProjPresentation" "toProj frame σ" end ProjPresentation end Modules end Scheme end AlgebraicGeometry
namespace AlgebraicGeometry.Scheme.Modules.ProjPresentation
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.ProjPresentation" in

private theorem _root_.AlgebraicGeometry.Scheme.Modules.ProjPresentation.σ_ne_zero_of_mem
    {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {M : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N) (i : Fin (N + 1)) {x : X}
    (hx : x ∈ 𝔓.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)) :
    𝔓.σ i ≠ 0 := by
  intro h0
  have hbij := 𝔓.frame i _ le_rfl
  apply AlgebraicGeometry.Scheme.one_ne_zero_of_mem hx
  apply hbij.1
  simp only [h0, map_zero, smul_zero]

end AlgebraicGeometry.Scheme.Modules.ProjPresentation
p2m_export "" "AlgebraicGeometry.Scheme.Modules.ProjPresentation.σ_ne_zero_of_mem"
namespace AlgebraicGeometry.Scheme.Modules.ProjPresentation
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.ProjPresentation" in

private theorem _root_.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_mem_chart
    {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {M : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N) (x : X) :
    ∃ i : Fin (N + 1), x ∈ 𝔓.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) := by
  have hx : 𝔓.toProj.base x ∈ (⨆ i : Fin (N + 1),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)) := by
    rw [Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X R N)]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  exact ⟨i, hi⟩

end AlgebraicGeometry.Scheme.Modules.ProjPresentation
p2m_export "" "AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_mem_chart"

theorem solution
    {R : Type} [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R)) (hA : AbelianSchemePropertyBundle R f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
    (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k) :
    0 < Scheme.Modules.geomFibreH0Finrank f 𝓛 k sk := by
  have := hA.proper
  obtain ⟨L⟩ := hA.hasGroupLaw
  obtain ⟨N, 𝔓, -⟩ := hva
  let : Algebra R k := sk.toAlgebra

  let algP : Algebra k Γ(Limits.pullback f (Spec.map (CommRingCat.ofHom sk)), ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))).appLE ⊤ ⊤ le_top).hom.toAlgebra
  let modP : Module k Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj 𝓛, ⊤) :=
    Module.compHom _ (algebraMap k Γ(Limits.pullback f (Spec.map (CommRingCat.ofHom sk)), ⊤))
  show 0 < Module.finrank k Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj 𝓛, ⊤)

  have hfin : Module.Finite k Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj 𝓛, ⊤) :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.finite_sections_of_isProper k
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))) _ (h𝓛.pullback _)

  obtain ⟨𝔓', -, -, -⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback (R := R) (A := k)
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom sk))) 𝔓
  let e : Spec (.of k) ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom sk)) :=
    Limits.pullback.lift (L.one (Spec.map (CommRingCat.ofHom sk))).1 (𝟙 _)
      (by rw [(L.one (Spec.map (CommRingCat.ofHom sk))).2, Category.id_comp])
  let x : ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom sk))) := e.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k)
  obtain ⟨i, hi⟩ := 𝔓'.exists_mem_chart x
  have hσ : 𝔓'.σ i ≠ 0 := 𝔓'.σ_ne_zero_of_mem i hi
  rw [Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨𝔓'.σ i, hσ⟩
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_geomFibreH0Finrank_pos_of_closedImmersionBySections
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.geomFibreH0Finrank_pos_of_closedImmersionBySections
    {R : Type} [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R)) (hA : AbelianSchemePropertyBundle R f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
    (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k) :
    0 < Scheme.Modules.geomFibreH0Finrank f 𝓛 k sk := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geomFibreH0Finrank_pos_of_closedImmersionBySections.solution
end
