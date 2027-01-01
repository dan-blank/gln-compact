import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.InvertibleSheaf.CubePullbackFormulaMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.ExistsInverseMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GroupTheory.AbelianGroups.CubicalFunctionMultiples
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ConnectedOverAlgebraicallyClosed
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "IsProper Scheme.Modules.pullback Spec Scheme Smooth Scheme.Modules.pullbackId Scheme.Modules GeometricallyConnected Scheme.Modules.tensorPow_zero Scheme.Modules.tensorPow_succ Scheme.Modules.IsInvertible Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso_monoidalV2 Scheme.Modules.IsInvertible.exists_tensor_inverse_monoidalV2 geometricallyConnected_of_isAlgClosed_of_isProper_of_connectedSpace" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom mk Modules.pullbackId Modules" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback Hom pullbackId tensor tensorPow" end Modules end Scheme end AlgebraicGeometry
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules" in
alias AlgebraicGeometry.Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso := AlgebraicGeometry.Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso_monoidalV2
namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "IsProper Scheme.Modules.pullback Spec Scheme Smooth Scheme.Modules.pullbackId Scheme.Modules GeometricallyConnected" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom mk Modules.pullbackId Modules" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback Hom pullbackId" namespace IsInvertible p2m_export "AlgebraicGeometry.Scheme.Modules.IsInvertible" "pullback mk" end IsInvertible end Modules end Scheme end AlgebraicGeometry

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry~Scheme.Modules.IsInvertible.exists_tensor_inverse FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2.AlgebraicGeometry"

open scoped CategoryTheory.MonObj

namespace MumfordFormula

section Skel

variable {C : Type*} [Category C] [MonoidalCategory C]

theorem cls_tensor (A B : C) : toSkeleton (A ⊗ B) = toSkeleton A * toSkeleton B :=
  Skeleton.toSkeleton_tensorObj A B

theorem cls_unit : toSkeleton (𝟙_ C) = (1 : Skeleton C) := Skeleton.one_eq.symm

end Skel

section TensorPow

variable {Z : Scheme.{u}}

theorem cls_tensorPow (N : Z.Modules) (n : ℕ) :
    toSkeleton (N.tensorPow n) = toSkeleton N ^ n := by
  induction n with
  | zero => rw [Scheme.Modules.tensorPow_zero, cls_unit, pow_zero]
  | succ n ih => rw [Scheme.Modules.tensorPow_succ, cls_tensor, ih, pow_succ]

end TensorPow


theorem half_sq_sub (n : ℤ) : n * (n - 1) / 2 = (n * n - n) / 2 := by
  congr 1; ring

theorem half_sq_add (n : ℤ) : n + n * (n - 1) / 2 = (n * n + n) / 2 := by
  have h : n * n + n = n * (n - 1) + n * 2 := by ring
  rw [h, Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0), add_comm]

theorem sq_add_nonneg (n : ℤ) : 0 ≤ (n * n + n) / 2 := by
  apply Int.ediv_nonneg _ (by norm_num)
  nlinarith

theorem sq_sub_nonneg (n : ℤ) : 0 ≤ (n * n - n) / 2 := by
  apply Int.ediv_nonneg _ (by norm_num)
  nlinarith


section Main

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) {Y : Over (Spec (CommRingCat.of k))}

noncomputable def Λ (f : Y ⟶ Over.mk t) : Skeleton Y.left.Modules :=
  toSkeleton ((Scheme.Modules.pullback f.left).obj L)

variable {k t L}

theorem cube (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) (f g h : Y ⟶ Over.mk t) :
    Λ k t L (f * g * h) * (Λ k t L f * (Λ k t L g * Λ k t L h)) =
      Λ k t L (f * g) * (Λ k t L (f * h) * Λ k t L (g * h)) := by
  obtain ⟨e⟩ := Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso k t hsm hpr hgc L hL f g h
  have := toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩
  simp only [cls_tensor] at this
  exact this

theorem isUnit_Λ (hL : Scheme.Modules.IsInvertible L) (f : Y ⟶ Over.mk t) : IsUnit (Λ k t L f) := by
  obtain ⟨M, -, ⟨e⟩⟩ := (hL.pullback f.left).exists_tensor_inverse
  have h := toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩
  rw [cls_tensor, cls_unit] at h
  exact IsUnit.of_mul_eq_one _ h

noncomputable def U (hL : Scheme.Modules.IsInvertible L) (f : Y ⟶ Over.mk t) : (Skeleton Y.left.Modules)ˣ := (isUnit_Λ hL f).unit

@[scoped simp] theorem U_val (hL : Scheme.Modules.IsInvertible L) (f : Y ⟶ Over.mk t) : (U hL f : Skeleton Y.left.Modules) = Λ k t L f :=
  rfl

theorem cubeU (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) (f g h : Y ⟶ Over.mk t) :
    U hL (f * g * h) * U hL f * U hL g * U hL h = U hL (f * g) * U hL (f * h) * U hL (g * h) := by
  ext
  simp only [Units.val_mul, U_val]
  have hc := cube hsm hpr hgc hL f g h
  simpa only [← mul_assoc] using hc

theorem U_one (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) : U hL (1 : Y ⟶ Over.mk t) = 1 := by
  have h := cubeU hsm hpr hgc hL (1 : Y ⟶ Over.mk t) 1 1
  simp only [mul_one] at h

  set e : Y ⟶ Over.mk t := 1
  have h' : U hL e * (U hL e * U hL e * U hL e) = 1 * (U hL e * U hL e * U hL e) := by
    rw [one_mul, ← mul_assoc, ← mul_assoc]; exact h
  exact mul_right_cancel h'

theorem U_sq (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) (f : Y ⟶ Over.mk t) : U hL (f * f) = U hL f ^ 3 * U hL f⁻¹ := by
  have h := cubeU hsm hpr hgc hL f f f⁻¹
  rw [mul_inv_cancel_right, mul_inv_cancel, U_one hsm hpr hgc hL, mul_one, mul_one] at h

  rw [← h, pow_succ, pow_two]

noncomputable def Λa (hL : Scheme.Modules.IsInvertible L) (x : Additive (Y ⟶ Over.mk t)) : Additive (Skeleton Y.left.Modules)ˣ :=
  Additive.ofMul (U hL (Additive.toMul x))

theorem Λa_ofMul (hL : Scheme.Modules.IsInvertible L) (f : Y ⟶ Over.mk t) : Λa hL (Additive.ofMul f) = Additive.ofMul (U hL f) := rfl

theorem Λa_zero (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) : Λa hL (0 : Additive (Y ⟶ Over.mk t)) = 0 := by
  change Additive.ofMul (U hL (1 : Y ⟶ Over.mk t)) = 0
  rw [U_one hsm hpr hgc hL, ofMul_one]

theorem Λa_cube (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) (x y z : Additive (Y ⟶ Over.mk t)) :
    Λa hL (x + y + z) - Λa hL (x + y) - Λa hL (x + z) - Λa hL (y + z) +
      Λa hL x + Λa hL y + Λa hL z = Λa hL (0 : Additive (Y ⟶ Over.mk t)) := by
  have h := congrArg Additive.ofMul (cubeU hsm hpr hgc hL (Additive.toMul x) (Additive.toMul y)
    (Additive.toMul z))
  simp only [ofMul_mul] at h
  have hx : ∀ a b : Additive (Y ⟶ Over.mk t),
      Additive.ofMul (U hL (Additive.toMul a * Additive.toMul b)) = Λa hL (a + b) := fun a b => rfl
  have hx3 : Additive.ofMul (U hL (Additive.toMul x * Additive.toMul y * Additive.toMul z)) =
      Λa hL (x + y + z) := rfl
  have h1 : ∀ a : Additive (Y ⟶ Over.mk t), Additive.ofMul (U hL (Additive.toMul a)) = Λa hL a :=
    fun a => rfl
  rw [hx3, hx, hx, hx, h1, h1, h1] at h
  rw [Λa_zero hsm hpr hgc hL]
  rw [show Λa hL (x + y + z) - Λa hL (x + y) - Λa hL (x + z) - Λa hL (y + z) +
      Λa hL x + Λa hL y + Λa hL z = (Λa hL (x + y + z) + Λa hL x + Λa hL y + Λa hL z) -
      (Λa hL (x + y) + Λa hL (x + z) + Λa hL (y + z)) by abel, h, sub_self]

theorem U_zpow (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) (f : Y ⟶ Over.mk t) (n : ℤ) :
    U hL (f ^ n) = U hL f ^ ((n * n + n) / 2) * U hL f⁻¹ ^ ((n * n - n) / 2) := by
  have q := AddCommGroup.apply_zsmul_add_eq_of_forall_cube (Λa (t := t) hL)
    (Λa_cube hsm hpr hgc hL) (Additive.ofMul f) 0 n
  rw [add_zero, add_zero, Λa_zero hsm hpr hgc hL, add_zero, sub_zero, zero_add] at q

  have h2 : Λa hL (2 • Additive.ofMul f) =
      3 • Additive.ofMul (U hL f) + Additive.ofMul (U hL f⁻¹) := by
    change Additive.ofMul (U hL (Additive.toMul (2 • Additive.ofMul f))) = _
    rw [toMul_nsmul, toMul_ofMul, pow_two, U_sq hsm hpr hgc hL, ofMul_mul, ofMul_pow]
  rw [h2, Λa_ofMul] at q
  have q' : Λa hL (n • Additive.ofMul f) =
      (n + n * (n - 1) / 2) • Additive.ofMul (U hL f) +
        (n * (n - 1) / 2) • Additive.ofMul (U hL f⁻¹) := by
    rw [q, add_zsmul]
    have e3 : (3 • Additive.ofMul (U hL f) + Additive.ofMul (U hL f⁻¹) - 2 • Additive.ofMul (U hL f))
        = Additive.ofMul (U hL f) + Additive.ofMul (U hL f⁻¹) := by abel
    rw [e3, zsmul_add]
    abel
  rw [half_sq_add, half_sq_sub] at q'
  have lhs : Λa hL (n • Additive.ofMul f) = Additive.ofMul (U hL (f ^ n)) := by
    change Additive.ofMul (U hL (Additive.toMul (n • Additive.ofMul f))) = _
    rw [toMul_zsmul, toMul_ofMul]
  rw [lhs] at q'
  have q'' := congrArg Additive.toMul q'
  rw [toMul_ofMul, toMul_add, toMul_zsmul, toMul_zsmul, toMul_ofMul, toMul_ofMul] at q''
  exact q''

theorem Λ_zpow (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) (f : Y ⟶ Over.mk t) (n : ℤ) :
    Λ k t L (f ^ n) =
      Λ k t L f ^ ((n * n + n) / 2).toNat * Λ k t L f⁻¹ ^ ((n * n - n) / 2).toNat := by
  have h := congrArg Units.val (U_zpow hsm hpr hgc hL f n)
  rw [Units.val_mul] at h
  rw [← Int.toNat_of_nonneg (sq_add_nonneg n), ← Int.toNat_of_nonneg (sq_sub_nonneg n)] at h
  rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
  simpa only [U_val, Int.toNat_of_nonneg (sq_add_nonneg n), Int.toNat_of_nonneg (sq_sub_nonneg n)]
    using h

theorem main (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) (f : Y ⟶ Over.mk t) (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback (f ^ n).left).obj L ≅
      ((Scheme.Modules.pullback f.left).obj L).tensorPow ((n * n + n) / 2).toNat ⊗
        ((Scheme.Modules.pullback (f⁻¹).left).obj L).tensorPow ((n * n - n) / 2).toNat) := by
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [cls_tensor, cls_tensorPow, cls_tensorPow]
  exact Λ_zpow hsm hpr hgc hL f n

end Main

end MumfordFormula
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2.MumfordFormula"

namespace NsmulPullbackTensorPowers

open NeronModelInfra GoodReductionJacobian

section Law

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f)

theorem left_one_pow (n : ℕ) :
    letI := G.grpObjOverMk
    ((𝟙 (Over.mk f)) ^ n).left = G.schemeNsmul n := by
  let := G.grpObjOverMk
  suffices h : overHomEquivSchemeHomOver (Over.mk f) f ((𝟙 (Over.mk f)) ^ n) =
      G.nsmul f n ⟨𝟙 A, Category.id_comp f⟩ from congrArg Subtype.val h
  induction n with
  | zero =>
    rw [pow_zero, G.overHomEquivSchemeHomOver_one]
    rfl
  | succ n ih =>
    rw [pow_succ, G.overHomEquivSchemeHomOver_mul, ih, RelativeGroupLaw.nsmul_succ]
    rfl

theorem left_one_inv :
    letI := G.grpObjOverMk
    ((𝟙 (Over.mk f))⁻¹).left = (G.inv f ⟨𝟙 A, Category.id_comp f⟩).1 := by
  let := G.grpObjOverMk
  exact congrArg Subtype.val (G.overHomEquivSchemeHomOver_inv (Over.mk f) (𝟙 (Over.mk f)))

end Law
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2.MumfordFormula"

noncomputable def tensorPowIso {X : Scheme.{u}} {M M' : X.Modules} (e : M ≅ M') : (n : ℕ) → (M.tensorPow n ≅ M'.tensorPow n)
  | 0 => Iso.refl _
  | n + 1 => tensorPowIso e n ⊗ᵢ e

theorem connectedSpace {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (hA : AbelianSchemePropertyBundle K f) : ConnectedSpace A := by
  obtain ⟨s⟩ := (inferInstance : Nonempty ↥(Spec (CommRingCat.of K)))
  have hs : f.base ⁻¹' {s} = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim _ _
  have h := hA.connectedFibres s
  rw [hs] at h
  exact connectedSpace_iff_univ.mpr h

end NsmulPullbackTensorPowers
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2.MumfordFormula"

open NsmulPullbackTensorPowers NeronModelInfra GoodReductionJacobian in
theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓛 ≅
      𝓛.tensorPow ((n * n + n) / 2) ⊗
        ((Scheme.Modules.pullback (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1).obj 𝓛).tensorPow ((n * n - n) / 2)) := by
  let : GrpObj (Over.mk f) := L.grpObjOverMk
  have : IsCommMonObj (Over.mk f) := L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr (fun t x y => hc t x y)
  have : IsProper f := hA.proper
  have : ConnectedSpace A := connectedSpace hA
  have hgc : GeometricallyConnected f :=
    AlgebraicGeometry.geometricallyConnected_of_isAlgClosed_of_isProper_of_connectedSpace K f
  obtain ⟨e⟩ := MumfordFormula.main hA.smooth hA.proper hgc h𝓛 (𝟙 (Over.mk f)) (n : ℤ)

  have e1 : (((n : ℤ) * n + n) / 2).toNat = (n * n + n) / 2 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg (MumfordFormula.sq_add_nonneg _)]
    push_cast
    rfl
  have hsub : ((n * n - n : ℕ) : ℤ) = (n : ℤ) * n - n := by
    rw [Nat.cast_sub (Nat.le_mul_self n)]
    push_cast
    rfl
  have e2 : (((n : ℤ) * n - n) / 2).toNat = (n * n - n) / 2 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg (MumfordFormula.sq_sub_nonneg _), Int.natCast_ediv, hsub]
    rfl
  rw [zpow_natCast, e1, e2, left_one_pow, left_one_inv] at e

  have eid := (Scheme.Modules.pullbackId A).app 𝓛
  exact ⟨e ≪≫ (tensorPowIso eid _ ⊗ᵢ Iso.refl _)⟩
end S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓛 ≅
      𝓛.tensorPow ((n * n + n) / 2) ⊗
        ((Scheme.Modules.pullback (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1).obj 𝓛).tensorPow ((n * n - n) / 2)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2.solution
end
