import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TorsionTranslationMultiplication
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.MultiplicationPullbackTranslationInvariant
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.ConstantScalarUnique
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.ConstantScalarPullback
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_existsUnique_isLevelPairingValue


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm

namespace LevelPairingWellDefined

variable {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))

def scal (c : k) (U : A.Opens) : Γ(A, U) :=
  A.presheaf.map (homOfLE (le_top (a := U))).op (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))

theorem scal_mul (c d : k) (U : A.Opens) : scal f (c * d) U = scal f c U * scal f d U := by
  simp [scal, map_mul]

theorem scal_one (U : A.Opens) : scal f 1 U = 1 := by
  simp [scal, map_one]

theorem IsConstScalar.comp {M : A.Modules} {σ τ : M ⟶ M} {c d : k}
    (hσ : IsConstScalar f σ c) (hτ : IsConstScalar f τ d) : IsConstScalar f (σ ≫ τ) (c * d) := by
  intro U s
  rw [Scheme.Modules.Hom.comp_app]
  change τ.app U (σ.app U s) = _
  rw [hσ U s, Scheme.Modules.Hom.app_smul, hτ U, ← mul_smul]
  change (scal f c U * scal f d U) • s = scal f (c * d) U • s
  rw [scal_mul]

theorem IsConstScalar.id (M : A.Modules) : IsConstScalar f (𝟙 M) 1 := by
  intro U s
  change s = scal f 1 U • s
  rw [scal_one, one_smul]

theorem IsConstScalar.conj {M N : A.Modules} (e : M ≅ N) {σ : N ⟶ N} {c : k}
    (hσ : IsConstScalar f σ c) : IsConstScalar f (e.hom ≫ σ ≫ e.inv) c := by
  intro U s
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  change e.inv.app U (σ.app U (e.hom.app U s)) = _
  rw [hσ U, Scheme.Modules.Hom.app_smul]
  change scal f c U • (e.hom.app U ≫ e.inv.app U) s = scal f c U • s
  rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]
  rfl

end LevelPairingWellDefined

open LevelPairingWellDefined

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (n : ℕ) (hn : (n : k) ≠ 0) (P Q : L.AlgPoints hc k) (hP : n • P = 0) (hQ : n • Q = 0) :
    ∃! c : k, IsLevelPairingValue f L 𝓛 n (RelativeGroupLaw.AlgPoints.toPoint P) (RelativeGroupLaw.AlgPoints.toPoint Q) c := by
  classical
  set x := RelativeGroupLaw.AlgPoints.toPoint P with hxdef
  set y := RelativeGroupLaw.AlgPoints.toPoint Q with hydef
  have hx : translation f L x ≫ L.schemeNsmul n = L.schemeNsmul n := AlgebraicGeometry.RiemannForm.translation_comp_schemeNsmul_of_nsmul_eq_zero k f L hc P n hP
  obtain ⟨β₀⟩ := AlgebraicGeometry.RiemannForm.nonempty_pullback_schemeNsmul_pullback_translation_iso k f L hc hA 𝓛 h𝓛 n Q hQ

  let Ψ := Scheme.Modules.pullback (translation f L x)
  let M : A.Modules := (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓛
  let M' : A.Modules := (Scheme.Modules.pullback (L.schemeNsmul n)).obj
    ((Scheme.Modules.pullback (translation f L y)).obj 𝓛)
  let tI : Ψ.obj M ≅ M := transportIso hx 𝓛
  let tI' : Ψ.obj M' ≅ M' := transportIso hx ((Scheme.Modules.pullback (translation f L y)).obj 𝓛)
  let σ : (M' ≅ M) → (M ⟶ M) := fun β => (β.symm ≪≫ tI'.symm ≪≫ Ψ.mapIso β ≪≫ tI).hom
  have hσ : ∀ β : M' ≅ M, σ β = β.inv ≫ tI'.inv ≫ Ψ.map β.hom ≫ tI.hom := fun β => by
    simp [σ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have hM : Scheme.Modules.IsInvertible M := h𝓛.pullback _

  have hkey : ∀ (β β' : M' ≅ M) (c c' : k), IsConstScalar f (σ β) c → IsConstScalar f (σ β') c' → c' = c := by
    intro β β' c c' h h'
    let u : M ≅ M := β.symm ≪≫ β'
    obtain ⟨cu, hcu, -⟩ := AlgebraicGeometry.RiemannForm.existsUnique_isConstScalar k f hA M hM u.hom
    obtain ⟨cu', hcu', -⟩ := AlgebraicGeometry.RiemannForm.existsUnique_isConstScalar k f hA M hM u.inv
    have hone : cu' * cu = 1 := by
      have h1 : IsConstScalar f (u.inv ≫ u.hom) (cu' * cu) := LevelPairingWellDefined.IsConstScalar.comp f hcu' hcu
      rw [u.inv_hom_id] at h1
      exact (AlgebraicGeometry.RiemannForm.existsUnique_isConstScalar k f hA M hM (𝟙 M)).unique h1 (LevelPairingWellDefined.IsConstScalar.id f M)
    have hΨu : IsConstScalar f (Ψ.map u.hom) cu :=
      AlgebraicGeometry.RiemannForm.isConstScalar_pullback_map k f (translation f L x) (translation_over f L x) hcu
    have hτ : IsConstScalar f (tI.inv ≫ Ψ.map u.hom ≫ tI.hom) cu := by
      have := LevelPairingWellDefined.IsConstScalar.conj f tI.symm hΨu
      simpa using this
    have hσ' : σ β' = u.inv ≫ σ β ≫ (tI.inv ≫ Ψ.map u.hom ≫ tI.hom) := by
      rw [hσ, hσ]
      have e1 : β'.inv = u.inv ≫ β.inv := by simp [u]
      have e2 : β'.hom = β.hom ≫ u.hom := by simp [u]
      rw [e1, e2, Functor.map_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have h3 : IsConstScalar f (σ β') (cu' * (c * cu)) := by
      rw [hσ']; exact LevelPairingWellDefined.IsConstScalar.comp f hcu' (LevelPairingWellDefined.IsConstScalar.comp f h hτ)
    have := (AlgebraicGeometry.RiemannForm.existsUnique_isConstScalar k f hA M hM (σ β')).unique h' h3
    rw [this, mul_comm c cu, ← mul_assoc, hone, one_mul]
  obtain ⟨c₀, hc₀, -⟩ := AlgebraicGeometry.RiemannForm.existsUnique_isConstScalar k f hA M hM (σ β₀)
  refine ⟨c₀, ⟨hx, β₀, hc₀⟩, ?_⟩
  rintro c' ⟨hx', β', hc'⟩
  exact hkey β₀ β' c₀ c' hc₀ hc'
end
end S_AlgebraicGeometry_RiemannForm_existsUnique_isLevelPairingValue
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm

theorem AlgebraicGeometry.RiemannForm.existsUnique_isLevelPairingValue
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (n : ℕ) (hn : (n : k) ≠ 0) (P Q : L.AlgPoints hc k) (hP : n • P = 0) (hQ : n • Q = 0) :
    ∃! c : k, IsLevelPairingValue f L 𝓛 n (RelativeGroupLaw.AlgPoints.toPoint P) (RelativeGroupLaw.AlgPoints.toPoint Q) c := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_existsUnique_isLevelPairingValue.solution
end
