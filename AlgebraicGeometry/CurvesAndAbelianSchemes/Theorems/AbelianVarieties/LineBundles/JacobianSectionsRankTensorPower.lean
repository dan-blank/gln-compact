import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishingAndRank
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfFiniteBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FiniteTensor
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_geomFibreH0Finrank_tensorPow_eq_pow_mul_of_hom_of_closedImmersionBySections


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
p2m_open "CategoryTheory.MonoidalCategory AlgebraicGeometry.Polarisation"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DegreePieces

noncomputable def powIso {X Y : Scheme.{0}} (p : X ⟶ Y) (𝓜 : Y.Modules) (𝓜' : X.Modules)
    (η : (Scheme.Modules.pullback p).obj 𝓜 ≅ 𝓜') :
    ∀ d : ℕ, (Scheme.Modules.pullback p).obj
        (Nat.rec (motive := fun _ => Y.Modules) (𝟙_ Y.Modules) (fun _ M => M ⊗ 𝓜) d) ≅ 𝓜'.tensorPow d
  | 0 => Scheme.Modules.pullbackTensorUnitObjIso p
  | d + 1 => Scheme.Modules.pullbackTensorObjIso p _ 𝓜 ≪≫ (powIso p 𝓜 𝓜' η d ⊗ᵢ η)

theorem finrank_eq_pow_mul_of_iso_tensorPow
    (k : Type) [Field k] [IsAlgClosed k] {X : Scheme.{0}} (fk : X ⟶ Spec (CommRingCat.of k))
    (Lk : RelativeGroupLaw k fk) (hAk : AbelianSchemePropertyBundle k fk) (g : ℕ)
    (hdimk : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(fk.base ⁻¹' {s}) = g)
    (𝓜 : X.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hfs : 𝓜.FiniteBySections fk)
    (d : ℕ) (hd : 0 < d) (𝓝 𝓝₁ : X.Modules) (e : 𝓝 ≅ 𝓜.tensorPow d) (e₁ : 𝓝₁ ≅ 𝓜.tensorPow 1) :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ fk.appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
    letI : Module k Γ(𝓝₁, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
    Module.finrank k Γ(𝓝, ⊤) = d ^ g * Module.finrank k Γ(𝓝₁, ⊤) := by
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ fk.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
  let : Module k Γ(𝓝₁, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
  let : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
  have hck : Lk.IsCommutative := hAk.isCommutative Lk
  have : Smooth fk := hAk.smooth
  have : IsProper fk := hAk.proper
  have : SmoothOfRelativeDimension g fk := Lk.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g hdimk
  obtain ⟨hK, hposg⟩ :=
    AlgebraicGeometry.Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections
      k fk Lk hck hAk g hdimk 𝓜 h𝓜 hfs
  have hpos : 0 < Module.finrank k Γ(𝓜, ⊤) := by
    have h := hposg k (RingHom.id k)
    rw [AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k fk 𝓜 h𝓜] at h
    exact h
  have h1 := (AlgebraicGeometry.Polarisation.subsingleton_HSucc_and_finrank_eq_pow_mul_of_iso_tensorPow
    k fk Lk hck hAk g 𝓜 h𝓜 hK hpos d hd 𝓝 e).2
  have h2 := (AlgebraicGeometry.Polarisation.subsingleton_HSucc_and_finrank_eq_pow_mul_of_iso_tensorPow
    k fk Lk hck hAk g 𝓜 h𝓜 hK hpos 1 one_pos 𝓝₁ e₁).2
  rw [h1, h2, one_pow, one_mul]

end DegreePieces

open DegreePieces in
theorem solution
    (S : Type) [CommRing S] {A B : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of S)) (g : B ⟶ Spec (CommRingCat.of S))
    (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)
    (hAc : LA.IsCommutative) (hBc : LB.IsCommutative)
    (hA : AbelianSchemePropertyBundle S f) (hB : AbelianSchemePropertyBundle S g)
    (𝓛A : A.Modules) (hA₁ : Scheme.Modules.IsInvertible 𝓛A) (hA₂ : Scheme.Modules.ClosedImmersionBySections 𝓛A f)
    (𝓛B : B.Modules) (hB₁ : Scheme.Modules.IsInvertible 𝓛B) (hB₂ : Scheme.Modules.ClosedImmersionBySections 𝓛B g)
    (gA : ℕ) (hdim : ∀ x : ↥(Spec (CommRingCat.of S)), topologicalKrullDim ↥(f.base ⁻¹' {x}) = gA)
    (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s)
    (hhom : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
        pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
          (LB.mul (t' ≫ s)
            ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
            ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k) (d : ℕ), 0 < d →
      Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
          (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
            (fun _ M => M ⊗ ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛A ⊗ (Scheme.Modules.pullback φ).obj 𝓛B)) d) k sk =
        d ^ gA * Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
          ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛A ⊗ (Scheme.Modules.pullback φ).obj 𝓛B) k sk := by
  intro k _ _ sk d hd

  obtain ⟨ψ, hψ⟩ : ∃ ψ : S →+* S', s = Spec.map (CommRingCat.ofHom ψ) :=
    ⟨(Spec.preimage s).hom, by rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩
  subst hψ
  clear hhom

  have : Smooth f := hA.smooth
  have hAX : AbelianSchemePropertyBundle S' (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) :=
    hA.of_isPullback (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ψ)))
  have : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) := hAX.smooth
  have hdimX : ∀ x : ↥(Spec (CommRingCat.of S')),
      topologicalKrullDim ↥((pullback.snd f (Spec.map (CommRingCat.ofHom ψ))).base ⁻¹' {x}) = gA :=
    AlgebraicGeometry.topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected ψ f hA.connectedFibres gA hdim
  have hAk : AbelianSchemePropertyBundle k
      (pullback.snd (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk))) :=
    hAX.of_isPullback (IsPullback.of_hasPullback _ (Spec.map (CommRingCat.ofHom sk)))
  have hdimk : ∀ x : ↥(Spec (CommRingCat.of k)),
      topologicalKrullDim ↥((pullback.snd (pullback.snd f (Spec.map (CommRingCat.ofHom ψ)))
        (Spec.map (CommRingCat.ofHom sk))).base ⁻¹' {x}) = gA :=
    AlgebraicGeometry.topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected sk _ hAX.connectedFibres gA hdimX

  let Lk : RelativeGroupLaw k (pullback.snd (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk))) :=
    (LA.baseChange (Spec.map (CommRingCat.ofHom ψ))).baseChange (Spec.map (CommRingCat.ofHom sk))

  have hLci : Scheme.Modules.ClosedImmersionBySections
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)))).obj
        ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom ψ)))).obj 𝓛A))
      (pullback.snd (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk))) :=
    AlgebraicGeometry.Scheme.Modules.ClosedImmersionBySections.pullback_of_isPullback sk _ (IsPullback.of_hasPullback _ _)
      (AlgebraicGeometry.Scheme.Modules.ClosedImmersionBySections.pullback_of_isPullback ψ _ (IsPullback.of_hasPullback _ _) hA₂)
  have hL : Scheme.Modules.FiniteBySections
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)))).obj
        ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom ψ)))).obj 𝓛A))
      (pullback.snd (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk))) := by
    obtain ⟨N, 𝔓, hci⟩ := hLci
    exact ⟨N, 𝔓, inferInstance⟩

  have hcomp : Spec.map (CommRingCat.ofHom (sk.comp ψ)) =
      Spec.map (CommRingCat.ofHom sk) ≫ Spec.map (CommRingCat.ofHom ψ) := by
    rw [← Spec.map_comp]; rfl
  have hφk_w : (pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)) ≫ φ) ≫ g =
      pullback.snd (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)) ≫
        Spec.map (CommRingCat.ofHom (sk.comp ψ)) := by
    rw [Category.assoc, hφ, ← Category.assoc, pullback.condition, Category.assoc, hcomp]
  let φk := pullback.lift
    (pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)) ≫ φ)
    (pullback.snd (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk))) hφk_w
  have hφk : φk ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (sk.comp ψ))) =
      pullback.snd (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)) :=
    pullback.lift_snd _ _ _

  have hBci : Scheme.Modules.ClosedImmersionBySections
      ((Scheme.Modules.pullback (pullback.fst g (Spec.map (CommRingCat.ofHom (sk.comp ψ))))).obj 𝓛B)
      (pullback.snd g (Spec.map (CommRingCat.ofHom (sk.comp ψ)))) :=
    AlgebraicGeometry.Scheme.Modules.ClosedImmersionBySections.pullback_of_isPullback (sk.comp ψ) _ (IsPullback.of_hasPullback _ _) hB₂
  obtain ⟨N', 𝔓B, -⟩ := hBci
  obtain ⟨𝔓', -, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq φk 𝔓B
  rw [hφk] at 𝔓'

  have hfs := AlgebraicGeometry.Scheme.Modules.FiniteBySections.tensor_of_projPresentation_monoidalV2 hL 𝔓'
  have hinv : Scheme.Modules.IsInvertible
      (((Scheme.Modules.pullback (pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)))).obj
        ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom ψ)))).obj 𝓛A)) ⊗
        (Scheme.Modules.pullback φk).obj
          ((Scheme.Modules.pullback (pullback.fst g (Spec.map (CommRingCat.ofHom (sk.comp ψ))))).obj 𝓛B)) :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor_monoidalV2 ((hA₁.pullback _).pullback _) ((hB₁.pullback _).pullback _)

  have hφk_fst : φk ≫ pullback.fst g (Spec.map (CommRingCat.ofHom (sk.comp ψ))) =
      pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)) ≫ φ :=
    pullback.lift_fst _ _ _
  let ηM : (Scheme.Modules.pullback
        (pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)))).obj
        ((Scheme.Modules.pullback φ).obj 𝓛B) ≅
      (Scheme.Modules.pullback φk).obj
        ((Scheme.Modules.pullback (pullback.fst g (Spec.map (CommRingCat.ofHom (sk.comp ψ))))).obj 𝓛B) :=
    (Scheme.Modules.pullbackComp _ _).app 𝓛B ≪≫ (Scheme.Modules.pullbackCongr hφk_fst.symm).app 𝓛B ≪≫
      ((Scheme.Modules.pullbackComp _ _).app 𝓛B).symm
  let η := Scheme.Modules.pullbackTensorObjIso
      (pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)))
      ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom ψ)))).obj 𝓛A)
      ((Scheme.Modules.pullback φ).obj 𝓛B) ≪≫
    whiskerLeftIso
      ((Scheme.Modules.pullback
        (pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom ψ))) (Spec.map (CommRingCat.ofHom sk)))).obj
        ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom ψ)))).obj 𝓛A)) ηM
  have main := finrank_eq_pow_mul_of_iso_tensorPow k _ Lk hAk gA hdimk _ hinv hfs d hd _ _
    (powIso _ _ _ η d) (η ≪≫ (Scheme.Modules.tensorPowOneIso _).symm)
  exact main
end S_GoodReductionJacobian_RelativeGroupLaw_geomFibreH0Finrank_tensorPow_eq_pow_mul_of_hom_of_closedImmersionBySections
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open MonoidalCategory

theorem GoodReductionJacobian.RelativeGroupLaw.geomFibreH0Finrank_tensorPow_eq_pow_mul_of_hom_of_closedImmersionBySections
    (S : Type) [CommRing S] {A B : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of S)) (g : B ⟶ Spec (CommRingCat.of S))
    (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)
    (hAc : LA.IsCommutative) (hBc : LB.IsCommutative)
    (hA : AbelianSchemePropertyBundle S f) (hB : AbelianSchemePropertyBundle S g)
    (𝓛A : A.Modules) (hA₁ : Scheme.Modules.IsInvertible 𝓛A) (hA₂ : Scheme.Modules.ClosedImmersionBySections 𝓛A f)
    (𝓛B : B.Modules) (hB₁ : Scheme.Modules.IsInvertible 𝓛B) (hB₂ : Scheme.Modules.ClosedImmersionBySections 𝓛B g)
    (gA : ℕ) (hdim : ∀ x : ↥(Spec (CommRingCat.of S)), topologicalKrullDim ↥(f.base ⁻¹' {x}) = gA)
    (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s)
    (hhom : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
        pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
          (LB.mul (t' ≫ s)
            ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
            ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k) (d : ℕ), 0 < d →
      Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
          (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
            (fun _ M => M ⊗ ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛A ⊗ (Scheme.Modules.pullback φ).obj 𝓛B)) d) k sk =
        d ^ gA * Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
          ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛A ⊗ (Scheme.Modules.pullback φ).obj 𝓛B) k sk := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_geomFibreH0Finrank_tensorPow_eq_pow_mul_of_hom_of_closedImmersionBySections.solution
end
