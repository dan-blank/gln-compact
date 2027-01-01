import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.InvertibleSheaf.TheoremOfTheCube
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.ExistsInverseMonoidal
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"
noncomputable section

namespace CubeFrame

variable {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))

abbrev AO : Over (Spec (CommRingCat.of k)) := Over.mk f

abbrev T : Scheme.{0} := pullback (pullback.fst f f ≫ f) f

noncomputable def frameIso : T f ≅ (AO f ⊗ AO f ⊗ AO f).left :=
  pullbackSymmetry (pullback.fst f f ≫ f) f

variable (x₀ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)

def pt : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ AO f := Over.homMk x₀.1 x₀.2

@[scoped simp] theorem pt_left : (pt f x₀).left = x₀.1 := rfl

theorem first_slice_eq_pullback_lift :
    (lift (toUnit (AO f ⊗ AO f) ≫ pt f x₀) (𝟙 (AO f ⊗ AO f)) : AO f ⊗ AO f ⟶ AO f ⊗ AO f ⊗ AO f).left ≫ (frameIso f).inv =
      pullback.lift (𝟙 (pullback f f)) ((pullback.fst f f ≫ f) ≫ x₀.1)
        (by rw [Category.id_comp, Category.assoc, x₀.2, Category.comp_id]) := by
  apply pullback.hom_ext <;> simp [frameIso, pt, pullback.lift_fst, pullback.lift_snd]

theorem second_slice_eq_pullback_lift :
    (lift (fst (AO f) (AO f)) (lift (toUnit (AO f ⊗ AO f) ≫ pt f x₀) (snd (AO f) (AO f))) :
        AO f ⊗ AO f ⟶ AO f ⊗ AO f ⊗ AO f).left ≫ (frameIso f).inv =
      pullback.lift (pullback.lift ((pullback.fst f f ≫ f) ≫ x₀.1) (pullback.snd f f)
          (by rw [Category.assoc, x₀.2, Category.comp_id, pullback.condition]))
        (pullback.fst f f) (by rw [← Category.assoc, pullback.lift_fst, Category.assoc, x₀.2, Category.comp_id]) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [frameIso, pt, pullback.lift_fst, pullback.lift_snd]
  · simp [frameIso, pt, pullback.lift_fst, pullback.lift_snd]

theorem third_slice_eq_pullback_lift :
    (lift (fst (AO f) (AO f)) (lift (snd (AO f) (AO f)) (toUnit (AO f ⊗ AO f) ≫ pt f x₀)) :
        AO f ⊗ AO f ⟶ AO f ⊗ AO f ⊗ AO f).left ≫ (frameIso f).inv =
      pullback.lift (pullback.lift (pullback.snd f f) ((pullback.fst f f ≫ f) ≫ x₀.1)
          (by rw [Category.assoc, x₀.2, Category.comp_id, pullback.condition]))
        (pullback.fst f f) (by rw [← Category.assoc, pullback.lift_fst, pullback.condition]) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [frameIso, pt, pullback.lift_fst, pullback.lift_snd]
  · simp [frameIso, pt, pullback.lift_fst, pullback.lift_snd]

variable {f}

def pullbackHomInvIso {X' Y' : Scheme.{0}} (e : X' ≅ Y') (M : X'.Modules) :
    (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback e.inv).obj M) ≅ M :=
  (Scheme.Modules.pullbackComp e.hom e.inv).app M ≪≫ (Scheme.Modules.pullbackCongr e.hom_inv_id).app M ≪≫
    (Scheme.Modules.pullbackId X').app M

def pullbackSliceIso {X' Y' W : Scheme.{0}} (e : X' ≅ Y') (M : X'.Modules) (g : W ⟶ Y') (s : W ⟶ X') (h : g ≫ e.inv = s) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback e.inv).obj M) ≅ (Scheme.Modules.pullback s).obj M :=
  (Scheme.Modules.pullbackComp g e.inv).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M

variable (f)

theorem theorem_of_the_cube_pullback_lift (hk : IsAlgClosed k) [IsProper f] [IsIntegral A]
    (x₀ y₀ z₀ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (M : (T f).Modules) (hM : Scheme.Modules.IsInvertible M)
    (h₁ : Nonempty ((Scheme.Modules.pullback (pullback.lift (𝟙 (pullback f f)) ((pullback.fst f f ≫ f) ≫ x₀.1)
        (by rw [Category.id_comp, Category.assoc, x₀.2, Category.comp_id]))).obj M ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.lift ((pullback.fst f f ≫ f) ≫ y₀.1) (pullback.snd f f)
          (by rw [Category.assoc, y₀.2, Category.comp_id, pullback.condition]))
        (pullback.fst f f) (by rw [← Category.assoc, pullback.lift_fst, Category.assoc, y₀.2, Category.comp_id]))).obj M ≅ 𝟙_ _))
    (h₃ : Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.lift (pullback.snd f f) ((pullback.fst f f ≫ f) ≫ z₀.1)
          (by rw [Category.assoc, z₀.2, Category.comp_id, pullback.condition]))
        (pullback.fst f f) (by rw [← Category.assoc, pullback.lift_fst, pullback.condition]))).obj M ≅ 𝟙_ _)) :
    Nonempty (M ≅ 𝟙_ _) := by
  have := hk
  let L : (AO f ⊗ AO f ⊗ AO f).left.Modules := (Scheme.Modules.pullback (frameIso f).inv).obj M
  have hL : Scheme.Modules.IsInvertible L := hM.pullback _
  have : IsProper (AO f).hom := inferInstanceAs (IsProper f)
  have : IsIntegral (AO f).left := inferInstanceAs (IsIntegral A)
  have : IsSeparated (AO f).hom := inferInstance
  have : LocallyOfFiniteType (AO f).hom := inferInstance
  have : QuasiCompact (AO f).hom := inferInstance
  obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂; obtain ⟨e₃⟩ := h₃
  obtain ⟨e⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2 k
    (AO f) (AO f) (AO f) (pt f x₀) (pt f y₀) (pt f z₀) L hL
    ⟨pullbackSliceIso (frameIso f) M _ _ (first_slice_eq_pullback_lift f x₀) ≪≫ e₁⟩
    ⟨pullbackSliceIso (frameIso f) M _ _ (second_slice_eq_pullback_lift f y₀) ≪≫ e₂⟩
    ⟨pullbackSliceIso (frameIso f) M _ _ (third_slice_eq_pullback_lift f z₀) ≪≫ e₃⟩
  exact ⟨(pullbackHomInvIso (frameIso f) M).symm ≪≫ (Scheme.Modules.pullback (frameIso f).hom).mapIso e ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso (frameIso f).hom⟩

end CubeFrame
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified.CubeFrame"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified.CubeFrame"

open NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

namespace BirigidifiedAdditivity

variable {X' Y' Z' : Scheme.{0}}

noncomputable def pullbackObjCongr {a b : X' ⟶ Y'} (h : a = b) (N : Y'.Modules) :
    (Scheme.Modules.pullback a).obj N ≅ (Scheme.Modules.pullback b).obj N := (Scheme.Modules.pullbackCongr h).app N

noncomputable def pbComp (a : X' ⟶ Y') (b : Y' ⟶ Z') (N : Z'.Modules) :
    (Scheme.Modules.pullback (a ≫ b)).obj N ≅ (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj N) :=
  ((Scheme.Modules.pullbackComp a b).app N).symm

noncomputable def pullbackIsoUnit (a : X' ⟶ Y') (N : Y'.Modules) (e : N ≅ 𝟙_ Y'.Modules) :
    (Scheme.Modules.pullback a).obj N ≅ 𝟙_ X'.Modules :=
  (Scheme.Modules.pullback a).mapIso e ≪≫ Scheme.Modules.pullbackTensorUnitObjIso a

end BirigidifiedAdditivity
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified.CubeFrame"

open BirigidifiedAdditivity CubeFrame in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓟 : (pullback f f).Modules) (h𝓟 : Scheme.Modules.IsInvertible 𝓟)
    (h₁ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓟 ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟) ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ addMor f L) (pullback.snd (pullback.fst f f ≫ f) f)
          (by rw [Category.assoc, addMor_over]; exact pullback.condition))).obj 𝓟 ≅
      (Scheme.Modules.pullback
        (pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ pullback.fst f f) (pullback.snd (pullback.fst f f ≫ f) f)
          (by rw [Category.assoc]; exact pullback.condition))).obj 𝓟 ⊗
      (Scheme.Modules.pullback
        (pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ pullback.snd f f) (pullback.snd (pullback.fst f f ≫ f) f)
          (by rw [Category.assoc, ← pullback.condition (f := f) (g := f)]; exact pullback.condition))).obj 𝓟) := by
  classical
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  have : IsProper f := hA.proper
  have : IsIntegral A := hA.isIntegral_of_field

  set m13 := pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ addMor f L) (pullback.snd (pullback.fst f f ≫ f) f)
      (by rw [Category.assoc, addMor_over]; exact pullback.condition) with hm13
  set p13 := pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ pullback.fst f f) (pullback.snd (pullback.fst f f ≫ f) f)
      (by rw [Category.assoc]; exact pullback.condition) with hp13
  set p23 := pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ pullback.snd f f) (pullback.snd (pullback.fst f f ≫ f) f)
      (by rw [Category.assoc, ← pullback.condition (f := f) (g := f)]; exact pullback.condition) with hp23

  set t₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k)) with ht₀def
  have ht₀ : t₀ = 𝟙 _ := Spec.map_id _
  set O : SchemeHomOver t₀ f := RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k) with hOdef
  have hO : O = L.one t₀ := rfl
  let O' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := ⟨O.1, by rw [O.2, ht₀]⟩
  have hO'1 : O'.1 ≫ f = 𝟙 _ := O'.2

  have hO' : O' = L.one (𝟙 _) := by
    have h := L.one_natural t₀ (𝟙 _) (𝟙 _) (by rw [Category.id_comp, ht₀])
    rw [← hO] at h
    apply Subtype.ext
    rw [← h, GoodReductionJacobian.schemeHomOverComp_coe, Category.id_comp]

  let z : A ⟶ pullback f f := pullback.lift (𝟙 A) (f ≫ O'.1) (by rw [Category.id_comp, Category.assoc, hO'1, Category.comp_id])
  let ιA : A ⟶ pullback f t₀ := pullback.lift (𝟙 A) f (by rw [Category.id_comp, ht₀, Category.comp_id])
  have hz : ιA ≫ sliceAt f O = z := by
    apply pullback.hom_ext
    · simp [z, ιA, sliceAt, pullback.lift_fst]
    · simp [z, ιA, sliceAt, pullback.lift_snd, pullback.lift_snd_assoc]
      rfl

  have tz : (Scheme.Modules.pullback z).obj 𝓟 ≅ 𝟙_ _ :=
    pullbackObjCongr hz.symm 𝓟 ≪≫ pbComp ιA (sliceAt f O) 𝓟 ≪≫ pullbackIsoUnit ιA _ e₁
  have tz' : (Scheme.Modules.pullback (z ≫ (pullbackSymmetry f f).hom)).obj 𝓟 ≅ 𝟙_ _ :=
    pbComp z _ 𝓟 ≪≫ pullbackObjCongr hz.symm _ ≪≫ pbComp ιA (sliceAt f O) _ ≪≫ pullbackIsoUnit ιA _ e₂

  have addMor_def : addMor f L = (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).1 := rfl
  have E2 : pullback.lift ((pullback.fst f f ≫ f) ≫ O'.1) (pullback.snd f f)
      (by rw [Category.assoc, hO'1, Category.comp_id, pullback.condition]) ≫ addMor f L = pullback.snd f f := by
    set ψ := pullback.lift ((pullback.fst f f ≫ f) ≫ O'.1) (pullback.snd f f)
      (by rw [Category.assoc, hO'1, Category.comp_id, pullback.condition]) with hψ
    have hψb : ψ ≫ (pullback.fst f f ≫ f) = pullback.fst f f ≫ f := by
      rw [← Category.assoc, hψ, pullback.lift_fst, Category.assoc, hO'1, Category.comp_id]
    have hnat := L.mul_natural (pullback.fst f f ≫ f) (pullback.fst f f ≫ f) ψ hψb
      ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
    have hP₁ : GoodReductionJacobian.schemeHomOverComp ψ hψb ⟨pullback.fst f f, rfl⟩ = L.one (pullback.fst f f ≫ f) := by
      rw [← L.one_natural (𝟙 _) (pullback.fst f f ≫ f) (pullback.fst f f ≫ f) (Category.comp_id _), ← hO']
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe]
      rw [hψ, pullback.lift_fst]
    have hP₂ : GoodReductionJacobian.schemeHomOverComp ψ hψb ⟨pullback.snd f f, pullback.condition.symm⟩ =
        ⟨pullback.snd f f, pullback.condition.symm⟩ := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe]
      rw [hψ, pullback.lift_snd]
    rw [hP₁, hP₂, L.one_mul] at hnat
    have := congrArg Subtype.val hnat
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
    rw [addMor_def]
    exact this
  have E3 : pullback.lift (pullback.snd f f) ((pullback.fst f f ≫ f) ≫ O'.1)
      (by rw [Category.assoc, hO'1, Category.comp_id, pullback.condition]) ≫ addMor f L = pullback.snd f f := by
    set ψ := pullback.lift (pullback.snd f f) ((pullback.fst f f ≫ f) ≫ O'.1)
      (by rw [Category.assoc, hO'1, Category.comp_id, pullback.condition]) with hψ
    have hψb : ψ ≫ (pullback.fst f f ≫ f) = pullback.fst f f ≫ f := by
      rw [← Category.assoc, hψ, pullback.lift_fst, pullback.condition]
    have hnat := L.mul_natural (pullback.fst f f ≫ f) (pullback.fst f f ≫ f) ψ hψb
      ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
    have hP₁ : GoodReductionJacobian.schemeHomOverComp ψ hψb ⟨pullback.fst f f, rfl⟩ =
        ⟨pullback.snd f f, pullback.condition.symm⟩ := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe]
      rw [hψ, pullback.lift_fst]
    have hP₂ : GoodReductionJacobian.schemeHomOverComp ψ hψb ⟨pullback.snd f f, pullback.condition.symm⟩ = L.one (pullback.fst f f ≫ f) := by
      rw [← L.one_natural (𝟙 _) (pullback.fst f f ≫ f) (pullback.fst f f ≫ f) (Category.comp_id _), ← hO']
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe]
      rw [hψ, pullback.lift_snd]
    rw [hP₁, hP₂, L.mul_one] at hnat
    have := congrArg Subtype.val hnat
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
    rw [addMor_def]
    exact this

  let s₁ : pullback f f ⟶ pullback (pullback.fst f f ≫ f) f :=
    pullback.lift (𝟙 (pullback f f)) ((pullback.fst f f ≫ f) ≫ O'.1) (by rw [Category.id_comp, Category.assoc, O'.2, Category.comp_id])
  let s₂ : pullback f f ⟶ pullback (pullback.fst f f ≫ f) f :=
    pullback.lift (pullback.lift ((pullback.fst f f ≫ f) ≫ O'.1) (pullback.snd f f)
        (by rw [Category.assoc, O'.2, Category.comp_id, pullback.condition]))
      (pullback.fst f f) (by rw [← Category.assoc, pullback.lift_fst, Category.assoc, O'.2, Category.comp_id])
  let s₃ : pullback f f ⟶ pullback (pullback.fst f f ≫ f) f :=
    pullback.lift (pullback.lift (pullback.snd f f) ((pullback.fst f f ≫ f) ≫ O'.1)
        (by rw [Category.assoc, O'.2, Category.comp_id, pullback.condition]))
      (pullback.fst f f) (by rw [← Category.assoc, pullback.lift_fst, pullback.condition])

  have c1m : s₁ ≫ m13 = addMor f L ≫ z := by
    apply pullback.hom_ext <;> simp [s₁, z, hm13, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc] <;> first | rfl | (rw [← Category.assoc, ← Category.assoc, addMor_over])
  have c1p : s₁ ≫ p13 = pullback.fst f f ≫ z := by
    apply pullback.hom_ext <;> simp [s₁, z, hp13, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
  have c1q : s₁ ≫ p23 = pullback.snd f f ≫ z := by
    apply pullback.hom_ext <;> simp [s₁, z, hp23, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.condition]
  have c2m : s₂ ≫ m13 = (pullbackSymmetry f f).hom := by
    apply pullback.hom_ext
    · rw [pullbackSymmetry_hom_comp_fst, Category.assoc, hm13, pullback.lift_fst, ← Category.assoc]
      simp only [s₂, pullback.lift_fst]
      exact E2
    · rw [pullbackSymmetry_hom_comp_snd, Category.assoc, hm13, pullback.lift_snd]; simp [s₂, pullback.lift_snd]
  have c2p : s₂ ≫ p13 = pullback.fst f f ≫ z ≫ (pullbackSymmetry f f).hom := by
    apply pullback.hom_ext <;> simp [s₂, z, hp13, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.condition] <;> first | rfl | (rw [← Category.assoc, ← Category.assoc, addMor_over]) | (rw [← Category.assoc, ← Category.assoc, ← pullback.condition])
  have c2q : s₂ ≫ p23 = (pullbackSymmetry f f).hom := by
    apply pullback.hom_ext <;> simp [s₂, hp23, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
  have c3m : s₃ ≫ m13 = (pullbackSymmetry f f).hom := by
    apply pullback.hom_ext
    · rw [pullbackSymmetry_hom_comp_fst, Category.assoc, hm13, pullback.lift_fst, ← Category.assoc]
      simp only [s₃, pullback.lift_fst]
      exact E3
    · rw [pullbackSymmetry_hom_comp_snd, Category.assoc, hm13, pullback.lift_snd]; simp [s₃, pullback.lift_snd]
  have c3p : s₃ ≫ p13 = (pullbackSymmetry f f).hom := by
    apply pullback.hom_ext <;> simp [s₃, hp13, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
  have c3q : s₃ ≫ p23 = pullback.fst f f ≫ z ≫ (pullbackSymmetry f f).hom := by
    apply pullback.hom_ext <;> simp [s₃, z, hp23, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.condition] <;> first | rfl | (rw [← Category.assoc, ← Category.assoc, addMor_over]) | (rw [← Category.assoc, ← Category.assoc, ← pullback.condition])

  set X := (Scheme.Modules.pullback m13).obj 𝓟 with hX
  set Y := (Scheme.Modules.pullback p13).obj 𝓟 with hY
  set Z := (Scheme.Modules.pullback p23).obj 𝓟 with hZ
  have hXi : Scheme.Modules.IsInvertible X := h𝓟.pullback _
  have hYZ : Scheme.Modules.IsInvertible (Y ⊗ Z) := (h𝓟.pullback _).tensor_monoidalV2 (h𝓟.pullback _)
  obtain ⟨D, hD, ⟨eD⟩⟩ := hYZ.exists_tensor_inverse_monoidalV2

  have r1 : (Scheme.Modules.pullback s₁).obj X ≅ (Scheme.Modules.pullback s₁).obj (Y ⊗ Z) :=
    (pbComp s₁ m13 𝓟).symm ≪≫ pullbackObjCongr c1m 𝓟 ≪≫ pbComp _ z 𝓟 ≪≫ pullbackIsoUnit _ _ tz ≪≫
      (λ_ (𝟙_ _)).symm ≪≫
      (tensorIso ((pbComp s₁ p13 𝓟).symm ≪≫ pullbackObjCongr c1p 𝓟 ≪≫ pbComp _ z 𝓟 ≪≫ pullbackIsoUnit _ _ tz)
        ((pbComp s₁ p23 𝓟).symm ≪≫ pullbackObjCongr c1q 𝓟 ≪≫ pbComp _ z 𝓟 ≪≫ pullbackIsoUnit _ _ tz)).symm ≪≫
      (Scheme.Modules.pullbackTensorObjIso s₁ Y Z).symm
  have r2 : (Scheme.Modules.pullback s₂).obj X ≅ (Scheme.Modules.pullback s₂).obj (Y ⊗ Z) :=
    (pbComp s₂ m13 𝓟).symm ≪≫ pullbackObjCongr c2m 𝓟 ≪≫ (λ_ _).symm ≪≫
      (tensorIso ((pbComp s₂ p13 𝓟).symm ≪≫ pullbackObjCongr c2p 𝓟 ≪≫ pbComp _ (z ≫ (pullbackSymmetry f f).hom) 𝓟 ≪≫ pullbackIsoUnit _ _ tz')
        ((pbComp s₂ p23 𝓟).symm ≪≫ pullbackObjCongr c2q 𝓟)).symm ≪≫
      (Scheme.Modules.pullbackTensorObjIso s₂ Y Z).symm
  have r3 : (Scheme.Modules.pullback s₃).obj X ≅ (Scheme.Modules.pullback s₃).obj (Y ⊗ Z) :=
    (pbComp s₃ m13 𝓟).symm ≪≫ pullbackObjCongr c3m 𝓟 ≪≫ (ρ_ _).symm ≪≫
      (tensorIso ((pbComp s₃ p13 𝓟).symm ≪≫ pullbackObjCongr c3p 𝓟)
        ((pbComp s₃ p23 𝓟).symm ≪≫ pullbackObjCongr c3q 𝓟 ≪≫ pbComp _ (z ≫ (pullbackSymmetry f f).hom) 𝓟 ≪≫ pullbackIsoUnit _ _ tz')).symm ≪≫
      (Scheme.Modules.pullbackTensorObjIso s₃ Y Z).symm

  have sliceM : ∀ (s : pullback f f ⟶ pullback (pullback.fst f f ≫ f) f),
      ((Scheme.Modules.pullback s).obj X ≅ (Scheme.Modules.pullback s).obj (Y ⊗ Z)) →
      ((Scheme.Modules.pullback s).obj (X ⊗ D) ≅ 𝟙_ _) := fun s r =>
    Scheme.Modules.pullbackTensorObjIso s X D ≪≫ whiskerRightIso r _ ≪≫
      (Scheme.Modules.pullbackTensorObjIso s (Y ⊗ Z) D).symm ≪≫ pullbackIsoUnit s _ eD
  obtain ⟨eM⟩ := CubeFrame.theorem_of_the_cube_pullback_lift f inferInstance O' O' O' (X ⊗ D) (hXi.tensor_monoidalV2 hD)
    ⟨sliceM s₁ r1⟩ ⟨sliceM s₂ r2⟩ ⟨sliceM s₃ r3⟩

  exact ⟨(ρ_ X).symm ≪≫ whiskerLeftIso X ((β_ _ _ ≪≫ eD).symm) ≪≫ (α_ X D (Y ⊗ Z)).symm ≪≫
    whiskerRightIso eM _ ≪≫ λ_ (Y ⊗ Z)⟩
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_addMorProd_iso_tensor_of_birigidified
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓟 : (pullback f f).Modules) (h𝓟 : Scheme.Modules.IsInvertible 𝓟)
    (h₁ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓟 ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟) ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ addMor f L) (pullback.snd (pullback.fst f f ≫ f) f)
          (by rw [Category.assoc, addMor_over]; exact pullback.condition))).obj 𝓟 ≅
      (Scheme.Modules.pullback
        (pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ pullback.fst f f) (pullback.snd (pullback.fst f f ≫ f) f)
          (by rw [Category.assoc]; exact pullback.condition))).obj 𝓟 ⊗
      (Scheme.Modules.pullback
        (pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ pullback.snd f f) (pullback.snd (pullback.fst f f ≫ f) f)
          (by rw [Category.assoc, ← pullback.condition (f := f) (g := f)]; exact pullback.condition))).obj 𝓟) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified.solution
end
