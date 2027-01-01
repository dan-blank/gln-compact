import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.H0InvariantUnderPicZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.SymmetricTwist
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.SymmetricTensorPowerVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTensorPower
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.FieldExtension
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_geomFibreH0Finrank_pos_of_iso_tensorPow_tensor_of_inPicZero_of_kernelPts_finite

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace FibreH0Positivity

p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.OModulePresheaf~twist~tensor AlgebraicGeometry.Scheme.TwoAffineOpenCover"

universe u

noncomputable def shuffle {X : Scheme.{u}} (a b c d : X.Modules) : (a ⊗ b) ⊗ (c ⊗ d) ≅ (a ⊗ c) ⊗ (b ⊗ d) :=
  α_ a b (c ⊗ d) ≪≫ whiskerLeftIso a ((α_ b c d).symm ≪≫ whiskerRightIso (β_ b c) d ≪≫ α_ c b d) ≪≫ (α_ a c (b ⊗ d)).symm

noncomputable def tensorPowTensorIso {X : Scheme.{u}} (M Q : X.Modules) :
    ∀ n : ℕ, (M ⊗ Q).tensorPow n ≅ M.tensorPow n ⊗ Q.tensorPow n
  | 0 => (λ_ (𝟙_ X.Modules)).symm
  | n + 1 => whiskerRightIso (tensorPowTensorIso M Q n) (M ⊗ Q) ≪≫ shuffle _ _ _ _

theorem isInvertible_tensorPow {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) :
    ∀ n : ℕ, Scheme.Modules.IsInvertible (M.tensorPow n)
  | 0 => Scheme.Modules.isInvertible_unit X
  | n + 1 => (isInvertible_tensorPow hM n).tensor_monoidalV2 hM

theorem inPicZero_tensorPow (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) {Q : A.Modules} (hQ : InPicZero f L Q) : ∀ n : ℕ, InPicZero f L (Q.tensorPow n)
  | 0 => inPicZero_tensorUnit k f L
  | n + 1 => InPicZero.tensor k f L (inPicZero_tensorPow k f L hQ n) hQ

theorem kernelPts_tensor_subset (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (M Q : A.Modules) (hQ : InPicZero f L Q) :
    kernelPts f L (M ⊗ Q) ⊆ kernelPts f L M := by
  intro x hx
  obtain ⟨e⟩ := (mem_kernelPts_iff_nonempty_pullback_translate_iso k f L (M ⊗ Q) x).mp hx
  obtain ⟨eQ⟩ := hQ.2 x
  obtain ⟨-, ⟨eQQ⟩⟩ := hQ.1.dual_monoidalV2
  refine (mem_kernelPts_iff_nonempty_pullback_translate_iso k f L M x).mpr ⟨?_⟩
  exact (ρ_ _).symm ≪≫ whiskerLeftIso _ eQQ.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso _ eQ.symm ≪≫ (pullbackTensorObjIso _ _ _).symm ≪≫ e) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ eQQ ≪≫ ρ_ _

theorem locIsoOnBase_of_iso {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    {M M' : A.Modules} (e : M ≅ M') : LocIsoOnBase f M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

theorem nonempty_orderedAffineCover (X : Scheme.{u}) [CompactSpace X] : Nonempty X.OrderedAffineCover := by
  classical
  let 𝒱 := X.affineCover.finiteSubcover
  let : LinearOrder 𝒱.I₀ := LinearOrder.lift' (Fintype.equivFin 𝒱.I₀) (Fintype.equivFin 𝒱.I₀).injective
  exact ⟨Scheme.OrderedAffineCover.mk (ι := 𝒱.I₀) (U := fun j => (𝒱.f j).opensRange)
    (isAffineOpen := fun j => isAffineOpen_opensRange (𝒱.f j)) (iSup_eq_top := 𝒱.iSup_opensRange)⟩

theorem geomFibreH0Finrank_id (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (𝒰 : A.OrderedAffineCover) :
    Scheme.Modules.geomFibreH0Finrank f M k (RingHom.id k) =
      (letI := moduleSectionsOfHom f M ⊤; Module.finrank k Γ(M, ⊤)) := by
  have hι : Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [CommRingCat.ofHom_id]; exact Spec.map_id _
  have : IsIso (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by rw [hι]; infer_instance
  have : IsIso (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k)))) := inferInstance
  have hpf : pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k))) ≫ f =
      pullback.snd f (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by
    rw [pullback.condition, hι, Category.comp_id]
  have : CompactSpace ↑(pullback f (Spec.map (CommRingCat.ofHom (RingHom.id k)))) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f (Spec.map (CommRingCat.ofHom (RingHom.id k))))
  obtain ⟨𝒰₀⟩ := nonempty_orderedAffineCover (pullback f (Spec.map (CommRingCat.ofHom (RingHom.id k))))
  change (letI := (moduleSectionsOfHom (pullback.snd f (Spec.map (CommRingCat.ofHom (RingHom.id k))))
      ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k))))).obj M) ⊤);
    Module.finrank k Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k))))).obj M, ⊤)) = _
  let i0 := moduleSectionsOfHom (pullback.snd f (Spec.map (CommRingCat.ofHom (RingHom.id k))))
      ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k))))).obj M) ⊤
  let i1 := moduleSectionsOfHom f M ⊤
  obtain ⟨e₀⟩ := OModulePresheaf.nonempty_sections_top_equiv_H0_ofModules
    (pullback.snd f (Spec.map (CommRingCat.ofHom (RingHom.id k))))
    ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k))))).obj M) 𝒰₀
  obtain ⟨e₁⟩ := OModulePresheaf.nonempty_sections_top_equiv_H0_ofModules f M 𝒰
  have h := OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso f
    (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k)))) M hM 𝒰₀ 𝒰 0
  rw [hpf, OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_zero] at h
  exact e₀.finrank_eq.trans (h.trans e₁.finrank_eq.symm)

end FibreH0Positivity

p2m_open "AlgebraicGeometry.OModulePresheaf~twist~tensor" in open FibreH0Positivity _root_.AlgebraicGeometry.Scheme.Modules _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (n : ℕ) (hn : 0 < n) (P : A.Modules) (hP : InPicZero f L P)
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow n ⊗ P)
    (hpos : ∀ (k' : Type) [Field k'] [IsAlgClosed k'] (sk : k →+* k'), 0 < Scheme.Modules.geomFibreH0Finrank f 𝓝 k' sk)
    (k' : Type) [Field k'] [IsAlgClosed k'] (sk : k →+* k') :
    0 < Scheme.Modules.geomFibreH0Finrank f 𝓜 k' sk := by
  classical
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : SmoothOfRelativeDimension g f :=
    GoodReductionJacobian.RelativeGroupLaw.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq L g hdim
  have : CompactSpace ↑A := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨𝒦⟩ := nonempty_orderedAffineCover A

  have hce := Scheme.Modules.geomFibreH0Finrank_comp_eq f 𝓜 h𝓜 k k' (RingHom.id k) sk
  rw [RingHom.comp_id] at hce
  rw [hce]

  obtain ⟨Q, hQ, hsym⟩ := exists_inPicZero_isSymmetric_tensor_of_kernelPts_finite k f L hc hA g hdim 𝓜 h𝓜 hK
  have h𝓜' : Scheme.Modules.IsInvertible (𝓜 ⊗ Q) := h𝓜.tensor_monoidalV2 hQ.1
  have hK' : (kernelPts f L (𝓜 ⊗ Q)).Finite := hK.subset (kernelPts_tensor_subset k f L 𝓜 Q hQ)

  have h𝓜'n : ∀ t : ℕ, Scheme.Modules.IsInvertible ((𝓜 ⊗ Q).tensorPow t) := isInvertible_tensorPow h𝓜'
  have hQn : InPicZero f L (Q.tensorPow n) := inPicZero_tensorPow k f L hQ n
  have hP' : InPicZero f L (Scheme.Modules.dual (Q.tensorPow n) ⊗ P) :=
    InPicZero.tensor k f L (InPicZero.dual k f L hQn) hP
  obtain ⟨-, ⟨eQQ⟩⟩ := hQn.1.dual_monoidalV2

  have e𝓝 : 𝓝 ≅ (𝓜 ⊗ Q).tensorPow n ⊗ (Scheme.Modules.dual (Q.tensorPow n) ⊗ P) :=
    e ≪≫ whiskerRightIso ((ρ_ _).symm ≪≫ whiskerLeftIso _ eQQ.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorPowTensorIso 𝓜 Q n).symm _) P ≪≫ α_ _ _ _

  have hKn : (kernelPts f L ((𝓜 ⊗ Q).tensorPow n)).Finite :=
    finite_kernelPts_of_iso_tensorPow_of_finite_kernelPts k f L hc hA (𝓜 ⊗ Q) h𝓜' hK' n hn _ (Iso.refl _)
  have hposn : 0 < Scheme.Modules.geomFibreH0Finrank f ((𝓜 ⊗ Q).tensorPow n) k (RingHom.id k) := by
    rw [← geomFibreH0Finrank_tensor_eq_of_inPicZero_of_kernelPts_finite k f L hc hA g hdim _ (h𝓜'n n) hKn _ hP'
      k (RingHom.id k), ← Scheme.Modules.geomFibreH0Finrank_eq_of_locIsoOnBase f (locIsoOnBase_of_iso e𝓝) k (RingHom.id k)]
    exact hpos k (RingHom.id k)
  rw [geomFibreH0Finrank_id k f _ (h𝓜'n n) 𝒦] at hposn

  have hvan : ∀ t : ℕ, 0 < t → ∀ i : ℕ, Subsingleton ((ofModules f ((𝓜 ⊗ Q).tensorPow t)).HSucc 𝒦 i) :=
    fun t ht i => subsingleton_HSucc_of_iso_tensorPow_of_isSymmetric_of_finite_kernelPts_of_exists_finrank_tensorPow_pos
      k f L hc hA (𝓜 ⊗ Q) h𝓜' hsym hK' ⟨n, hn, hposn⟩ t ht _ (Iso.refl _) 𝒦 i

  obtain ⟨χ₁, hχ⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_forall_eulerChar_tensorPow_eq_mul_pow
    k f L hc hA g 𝒦 (𝓜 ⊗ Q) h𝓜'

  have hn' := OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc f
    ((𝓜 ⊗ Q).tensorPow n) ((𝓜 ⊗ Q).tensorPow n) (Iso.refl _) 𝒦 (hvan n hn)
  rw [hχ n] at hn'
  have hχpos : 0 < χ₁ := by
    have hng : (0 : ℤ) < (n : ℤ) ^ g := pow_pos (by exact_mod_cast hn) g
    have : (0 : ℤ) < χ₁ * (n : ℤ) ^ g := by rw [← hn']; exact_mod_cast hposn
    exact (mul_pos_iff_of_pos_right hng).mp this

  have h1 := OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc f
    ((𝓜 ⊗ Q).tensorPow 1) (𝓜 ⊗ Q) (tensorPowOneIso (𝓜 ⊗ Q)).symm 𝒦 (hvan 1 one_pos)
  rw [hχ 1, Nat.cast_one, one_pow, mul_one] at h1
  have hpos' : 0 < (letI := moduleSectionsOfHom f (𝓜 ⊗ Q) ⊤; Module.finrank k Γ(𝓜 ⊗ Q, ⊤)) := by
    have : (0 : ℤ) < _ := h1 ▸ hχpos
    exact_mod_cast this
  rw [← geomFibreH0Finrank_id k f _ h𝓜' 𝒦,
    geomFibreH0Finrank_tensor_eq_of_inPicZero_of_kernelPts_finite k f L hc hA g hdim 𝓜 h𝓜 hK Q hQ k (RingHom.id k)] at hpos'
  exact hpos'
end S_AlgebraicGeometry_Polarisation_geomFibreH0Finrank_pos_of_iso_tensorPow_tensor_of_inPicZero_of_kernelPts_finite
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.geomFibreH0Finrank_pos_of_iso_tensorPow_tensor_of_inPicZero_of_kernelPts_finite
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (n : ℕ) (hn : 0 < n) (P : A.Modules) (hP : InPicZero f L P)
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow n ⊗ P)
    (hpos : ∀ (k' : Type) [Field k'] [IsAlgClosed k'] (sk : k →+* k'), 0 < Scheme.Modules.geomFibreH0Finrank f 𝓝 k' sk)
    (k' : Type) [Field k'] [IsAlgClosed k'] (sk : k →+* k') :
    0 < Scheme.Modules.geomFibreH0Finrank f 𝓜 k' sk := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_geomFibreH0Finrank_pos_of_iso_tensorPow_tensor_of_inPicZero_of_kernelPts_finite.solution
end
