import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GroupTheory.AbelianGroups.PolynomialFunctionBoundedDegree
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.EulerHilbertPolynomial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionLowerBound
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GroupTheory.AbelianGroups.CubicalFunctionMultiples
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IrreducibleOverAlgClosed
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEulerCharacteristicLeadingCoefficient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianMultiplicationPullbackLineBundle
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianFiniteOrderAutomorphismFixingTorsion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.EulerHilbertPolynomialMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SnapperMultivariatePolynomial
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq


universe u v

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TensorProduct Opposite"

noncomputable section

namespace MultivariateSnapper

p2m_open "AlgebraicGeometry.OModulePresheaf~zero Polynomial AlgebraicGeometry.Polynomial"

section Pic

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
  (K : V.OrderedAffineCover) (M : V.Modules)

variable (hc : (ofModules π M).IsCoherent) (hq : (ofModules π M).IsQuasicoherent)
  (Y : TopologicalSpace.Closeds V) (hY : (ofModules π M).SupportedIn Y) (d : ℕ) (hd : topologicalKrullDim Y ≤ d)

include hc hq hY hd

theorem _root_.AlgebraicGeometry.OModulePresheaf.exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq {ι : Type v} [Fintype ι] (L : ι → V.Modules) (hL : ∀ i, Scheme.Modules.IsInvertible (L i)) :
    ∃ P : MvPolynomial ι ℚ, P.totalDegree ≤ d ∧
      ∀ (a b : ι → ℕ) (N : V.Modules),
        toSkeleton N * ∏ i, toSkeleton (L i) ^ b i = ∏ i, toSkeleton (L i) ^ a i →
          ((ofModules π (M ⊗ N)).eulerChar K : ℚ) = MvPolynomial.eval (fun i => (a i : ℚ) - (b i : ℚ)) P :=
  _root_.AlgebraicGeometry.OModulePresheaf.exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2 π K M hc hq Y hY d hd L hL

end Pic

end MultivariateSnapper

end
end S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq
end FermatProofs
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isInvertible_coeff_pos_forall_eulerChar_tensorPow_eq


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

universe u

theorem _root_.GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isInvertible_coeff_pos_forall_eulerChar_tensorPow_eq
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ ∃ q : Polynomial ℚ, 0 < q.coeff g ∧
      ∀ m : ℕ, ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by

  have : IsIntegral A := hA.isIntegral_of_field

  have hdim : topologicalKrullDim A = g :=
    le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le f g)
      (SmoothOfRelativeDimension.le_topologicalKrullDim f g)

  obtain ⟨𝓛, h𝓛, hfs⟩ := AbelianSchemePropertyBundle.exists_isInvertible_finiteBySections K f hA

  obtain ⟨q, hq, h⟩ :=
    Scheme.Modules.FiniteBySections.exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq f g hdim 𝓛 h𝓛 hfs 𝒦
  exact ⟨𝓛, h𝓛, q, hq, h⟩
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isInvertible_coeff_pos_forall_eulerChar_tensorPow_eq
end FermatProofs
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle


noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

open scoped CategoryTheory.MonObj

universe u

namespace OneParameterDegree

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

def IsHom (L : RelativeGroupLaw K f) (β : SchemeHomOver f f) : Prop :=
  ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
    (L.mul t x y) ⊚ β = L.mul t (x ⊚ β) (y ⊚ β)

section Points

variable (L : RelativeGroupLaw K f)

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero.MultiplicationIsogenyDegree (compT_mul compT_one)
def evalHom {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (z : SchemeHomOver t f) :
    letI := L.pointGroup f; letI := L.pointGroup t; SchemeHomOver f f →* SchemeHomOver t f :=
  letI := L.pointGroup f; letI := L.pointGroup t
  { toFun := fun δ => z ⊚ δ
    map_one' := compT_one L z
    map_mul' := fun β δ => compT_mul L z β δ }

end Points

section HomSubgroup

variable (L : RelativeGroupLaw K f) (hc : L.IsCommutative)

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero.MultiplicationIsogenyDegree (compT_mul compT_one)
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le.SerreLemmaAbelianVariety (comp_inv)
include hc in

def homSubgroup : letI := L.pointCommGroup hc f; Subgroup (SchemeHomOver f f) :=
  letI := L.pointCommGroup hc f
  { carrier := {β | IsHom L β}
    mul_mem' := by
      intro β δ hβ hδ T t x y
      change (L.mul t x y) ⊚ (L.mul f β δ) = L.mul t (x ⊚ L.mul f β δ) (y ⊚ L.mul f β δ)
      rw [compT_mul, compT_mul, compT_mul, hβ, hδ]
      let := L.pointCommGroup hc t
      change (x ⊚ β * (y ⊚ β)) * (x ⊚ δ * (y ⊚ δ)) = (x ⊚ β * (x ⊚ δ)) * (y ⊚ β * (y ⊚ δ))
      exact mul_mul_mul_comm _ _ _ _
    one_mem' := by
      intro T t x y
      change (L.mul t x y) ⊚ (L.one f) = L.mul t (x ⊚ L.one f) (y ⊚ L.one f)
      rw [compT_one, compT_one, compT_one, L.one_mul]
    inv_mem' := by
      intro β hβ T t x y
      change (L.mul t x y) ⊚ (L.inv f β) = L.mul t (x ⊚ L.inv f β) (y ⊚ L.inv f β)
      let := L.pointCommGroup hc t
      rw [comp_inv, comp_inv, comp_inv, hβ]
      change (x ⊚ β * (y ⊚ β))⁻¹ = (x ⊚ β)⁻¹ * (y ⊚ β)⁻¹
      rw [mul_inv] }

theorem isHom_zpow_mul {α β : SchemeHomOver f f} (hα : IsHom L α) (hβ : IsHom L β) (n : ℤ) :
    letI := L.pointCommGroup hc f; IsHom L (α ^ n * β) := by
  let := L.pointCommGroup hc f
  have h1 : α ^ n ∈ homSubgroup L hc := Subgroup.zpow_mem (homSubgroup L hc) (show α ∈ homSubgroup L hc from hα) n
  have h2 : β ∈ homSubgroup L hc := hβ
  have hm : α ^ n * β ∈ homSubgroup L hc := Subgroup.mul_mem (homSubgroup L hc) h1 h2
  exact hm

end HomSubgroup

private theorem _root_.OneParameterDegree.geometricallyConnected [IsAlgClosed K] (hA : AbelianSchemePropertyBundle K f) :
    GeometricallyConnected f := by
  have : IsIntegral A := GoodReductionJacobian.AbelianSchemePropertyBundle.isIntegral_of_field hA
  have : IrreducibleSpace A := inferInstance
  have : GeometricallyIrreducible f := GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed f
  exact GeometricallyIrreducible.geometricallyConnected f

p2m_export "OneParameterDegree" "geometricallyConnected"

def unbundleHom (L : RelativeGroupLaw K f) (hc : L.IsCommutative) :
    letI := L.grpObjOverMk; letI := L.pointCommGroup hc f;
    (Over.mk f ⟶ Over.mk f) →* SchemeHomOver f f :=
  letI := L.grpObjOverMk; letI := L.pointCommGroup hc f
  { toFun := overHomToSchemeHomOver
    map_one' := L.overHomToSchemeHomOver_one f
    map_mul' := fun a b => L.overHomToSchemeHomOver_mul f a b }

theorem unbundle_zpow_mul (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (α β : SchemeHomOver f f) (n : ℤ) :
    letI := L.grpObjOverMk; letI := L.pointCommGroup hc f;
    overHomToSchemeHomOver ((schemeHomOverToOverHom α) ^ n * schemeHomOverToOverHom β) = α ^ n * β := by
  let := L.grpObjOverMk; let := L.pointCommGroup hc f
  have h := map_mul (unbundleHom L hc) ((schemeHomOverToOverHom α) ^ n) (schemeHomOverToOverHom β)
  rw [map_zpow] at h
  change overHomToSchemeHomOver _ = (overHomToSchemeHomOver (schemeHomOverToOverHom α)) ^ n *
    overHomToSchemeHomOver (schemeHomOverToOverHom β) at h
  rwa [overHomToSchemeHomOver_schemeHomOverToOverHom, overHomToSchemeHomOver_schemeHomOverToOverHom] at h

theorem unbundle_mul (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (α β : SchemeHomOver f f) :
    letI := L.grpObjOverMk; letI := L.pointCommGroup hc f;
    overHomToSchemeHomOver (schemeHomOverToOverHom α * schemeHomOverToOverHom β) = α * β := by
  simpa only [zpow_one] using unbundle_zpow_mul L hc α β 1

theorem unbundle_inv (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (α : SchemeHomOver f f) :
    letI := L.grpObjOverMk; letI := L.pointCommGroup hc f;
    overHomToSchemeHomOver (schemeHomOverToOverHom α)⁻¹ = α⁻¹ := by
  let := L.grpObjOverMk; let := L.pointCommGroup hc f
  have h := map_inv (unbundleHom L hc) (schemeHomOverToOverHom α)
  change overHomToSchemeHomOver _ = (overHomToSchemeHomOver (schemeHomOverToOverHom α))⁻¹ at h
  rwa [overHomToSchemeHomOver_schemeHomOverToOverHom] at h

theorem left_zpow_mul (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (α β : SchemeHomOver f f) (n : ℤ) :
    letI := L.grpObjOverMk; letI := L.pointCommGroup hc f;
    ((schemeHomOverToOverHom α) ^ n * schemeHomOverToOverHom β).left = (α ^ n * β).1 :=
  congrArg Subtype.val (unbundle_zpow_mul L hc α β n)

theorem left_mul (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (α β : SchemeHomOver f f) :
    letI := L.grpObjOverMk; letI := L.pointCommGroup hc f;
    (schemeHomOverToOverHom α * schemeHomOverToOverHom β).left = (α * β).1 :=
  congrArg Subtype.val (unbundle_mul L hc α β)

theorem left_inv (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (α : SchemeHomOver f f) :
    letI := L.grpObjOverMk; letI := L.pointCommGroup hc f;
    ((schemeHomOverToOverHom α)⁻¹).left = (α⁻¹).1 :=
  congrArg Subtype.val (unbundle_inv L hc α)

section Cube

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) {Y : Over (Spec (CommRingCat.of k))}

variable {k t L}

attribute [local simp] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2.MumfordFormula.U_val

def c2 (n : ℤ) : ℕ := (n * (n - 1) / 2).toNat

theorem c2_cast (n : ℤ) : ((c2 n : ℕ) : ℤ) = n * (n - 1) / 2 := by
  rw [c2, Int.toNat_of_nonneg]
  apply Int.ediv_nonneg _ (by norm_num)
  rcases le_or_gt 1 n with h | h
  · nlinarith
  · have h' : n ≤ 0 := by omega
    nlinarith

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2.MumfordFormula (U U_sq Λa Λa_cube Λa_ofMul Λa_zero)
theorem U_line (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) (f h : Y ⟶ Over.mk t) (n : ℤ) :
    U hL (f ^ n * h) = U hL h * (U hL (f * h) * (U hL h)⁻¹) ^ n * (U hL f * U hL f⁻¹) ^ (c2 n) := by
  have q := AddCommGroup.apply_zsmul_add_eq_of_forall_cube (Λa (t := t) hL)
    (Λa_cube hsm hpr hgc hL) (Additive.ofMul f) (Additive.ofMul h) n
  have h2 : Λa hL (2 • Additive.ofMul f) =
      3 • Additive.ofMul (U hL f) + Additive.ofMul (U hL f⁻¹) := by
    change Additive.ofMul (U hL (Additive.toMul (2 • Additive.ofMul f))) = _
    rw [toMul_nsmul, toMul_ofMul, pow_two, U_sq hsm hpr hgc hL, ofMul_mul, ofMul_pow]
  have e3 : Λa hL (2 • Additive.ofMul f) - 2 • Λa hL (Additive.ofMul f) + Λa hL (0 : Additive (Y ⟶ Over.mk t)) =
      Additive.ofMul (U hL f) + Additive.ofMul (U hL f⁻¹) := by
    rw [h2, Λa_zero hsm hpr hgc hL, Λa_ofMul]; abel
  rw [e3, ← c2_cast, natCast_zsmul] at q
  have lhs : Λa hL (n • Additive.ofMul f + Additive.ofMul h) = Additive.ofMul (U hL (f ^ n * h)) := by
    change Additive.ofMul (U hL (Additive.toMul (n • Additive.ofMul f + Additive.ofMul h))) = _
    rw [toMul_add, toMul_zsmul, toMul_ofMul, toMul_ofMul]
  have hfh : Λa hL (Additive.ofMul f + Additive.ofMul h) = Additive.ofMul (U hL (f * h)) := rfl
  rw [lhs, hfh, Λa_ofMul] at q
  have q' := congrArg Additive.toMul q
  have q'' : U hL (f ^ n * h) = U hL h * (U hL (f * h) / U hL h) ^ n * (U hL f * U hL f⁻¹) ^ (c2 n) := by
    simpa only [toMul_ofMul, toMul_add, toMul_zsmul, toMul_sub, toMul_nsmul] using q'
  rw [q'', div_eq_mul_inv]

theorem U_line_toNat (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L) (f h : Y ⟶ Over.mk t) (n : ℤ) :
    U hL (f ^ n * h) * (U hL (f * h) * (U hL h)⁻¹) ^ (-n).toNat =
      U hL h * (U hL (f * h) * (U hL h)⁻¹) ^ n.toNat * (U hL f * U hL f⁻¹) ^ (c2 n) := by
  rw [U_line hsm hpr hgc hL f h n]
  set W := U hL (f * h) * (U hL h)⁻¹
  set V := (U hL f * U hL f⁻¹) ^ (c2 n)
  have hW : W ^ n * W ^ (-n).toNat = W ^ n.toNat := by
    rw [← zpow_natCast, ← zpow_add, ← zpow_natCast]; congr 1; omega
  rw [mul_right_comm (U hL h * W ^ n) V (W ^ (-n).toNat), mul_assoc (U hL h), hW]

end Cube

section Chi

variable (f)

theorem krullDim_top_le (g : ℕ) [SmoothOfRelativeDimension g f] :
    topologicalKrullDim (⊤ : TopologicalSpace.Closeds A) ≤ g :=
  (topologicalKrullDim_subspace_le A _).trans (SmoothOfRelativeDimension.topologicalKrullDim_le f g)

end Chi

section Alg

p2m_open "Polynomial AlgebraicGeometry.Polynomial"

def lineSubst (P : MvPolynomial (Fin 3) ℚ) (n c : ℚ) : ℚ[X] :=
  MvPolynomial.aeval (![X, C n * X, C c * X] : Fin 3 → ℚ[X]) P

theorem lineSubst_eval (P : MvPolynomial (Fin 3) ℚ) (n c m : ℚ) :
    (lineSubst P n c).eval m = MvPolynomial.eval ![m, n * m, c * m] P := by
  have h : (fun i => Polynomial.aeval m ((![X, C n * X, C c * X] : Fin 3 → ℚ[X]) i)) = ![m, n * m, c * m] := by
    funext i; fin_cases i <;> simp
  rw [lineSubst, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, h,
    MvPolynomial.aeval_eq_eval]

def topCoeff (P : MvPolynomial (Fin 3) ℚ) (g : ℕ) : ℚ[X] :=
  ∑ s ∈ P.support, if s 0 + s 1 + s 2 = g then
    C (P.coeff s) * X ^ (s 1) * (C (1 / 2 : ℚ) * X * (X - 1)) ^ (s 2) else 0

theorem lineSubst_eq_sum (P : MvPolynomial (Fin 3) ℚ) (n c : ℚ) :
    lineSubst P n c = ∑ s ∈ P.support, C (P.coeff s * n ^ (s 1) * c ^ (s 2)) * X ^ (s 0 + s 1 + s 2) := by
  rw [lineSubst, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    algebraMap_eq]
  rw [mul_pow, mul_pow, ← C_pow, ← C_pow, C_mul, C_mul, pow_add, pow_add]
  ring

theorem coeff_lineSubst (P : MvPolynomial (Fin 3) ℚ) (g : ℕ) (n c : ℚ) :
    (lineSubst P n c).coeff g = ∑ s ∈ P.support, if s 0 + s 1 + s 2 = g then P.coeff s * n ^ (s 1) * c ^ (s 2) else 0 := by
  rw [lineSubst_eq_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul_X_pow]
  simp only [@eq_comm _ g]

theorem topCoeff_eval (P : MvPolynomial (Fin 3) ℚ) (g : ℕ) (n : ℚ) :
    (topCoeff P g).eval n = (lineSubst P n (n * (n - 1) / 2)).coeff g := by
  rw [coeff_lineSubst, topCoeff, eval_finsetSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · simp only [eval_mul, eval_pow, eval_C, eval_X, eval_sub, eval_one]
    ring
  · simp

theorem natDegree_topCoeff_le (P : MvPolynomial (Fin 3) ℚ) (g : ℕ) : (topCoeff P g).natDegree ≤ 2 * g := by
  rw [topCoeff]
  apply natDegree_sum_le_of_forall_le
  intro s _
  split_ifs with h
  · calc (C (P.coeff s) * X ^ (s 1) * (C (1 / 2 : ℚ) * X * (X - 1)) ^ (s 2)).natDegree
          ≤ (C (P.coeff s) * X ^ (s 1)).natDegree + ((C (1 / 2 : ℚ) * X * (X - 1)) ^ (s 2)).natDegree :=
            natDegree_mul_le
      _ ≤ (s 1) + 2 * (s 2) := by
            apply add_le_add
            · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
            · refine (natDegree_pow_le).trans ?_
              rw [mul_comm 2]
              apply Nat.mul_le_mul_left
              calc (C (1 / 2 : ℚ) * X * (X - 1)).natDegree ≤ (C (1 / 2 : ℚ) * X).natDegree + (X - 1 : ℚ[X]).natDegree :=
                    natDegree_mul_le
                _ ≤ 1 + 1 := add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le)
                    ((natDegree_sub_le _ _).trans (by simp))
      _ ≤ 2 * g := by omega
  · simp

end Alg

section LineA

variable [IsAlgClosed K] (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
  (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (α β : SchemeHomOver f f)

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero.MultiplicationIsogenyDegree (isCommMonObj)
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2.MumfordFormula (U)
include hA h𝓛 in

theorem line_A (n : ℤ) :
    letI := L.pointCommGroup hc f
    ∃ u0 uab ua uai uγ : (Skeleton A.Modules)ˣ,
      u0.val = toSkeleton ((Scheme.Modules.pullback β.1).obj 𝓛) ∧
      uab.val = toSkeleton ((Scheme.Modules.pullback (α * β).1).obj 𝓛) ∧
      ua.val = toSkeleton ((Scheme.Modules.pullback α.1).obj 𝓛) ∧
      uai.val = toSkeleton ((Scheme.Modules.pullback (α⁻¹).1).obj 𝓛) ∧
      uγ.val = toSkeleton ((Scheme.Modules.pullback (α ^ n * β).1).obj 𝓛) ∧
      uγ * (uab * u0⁻¹) ^ (-n).toNat = u0 * (uab * u0⁻¹) ^ n.toNat * (ua * uai) ^ (c2 n) := by
  let := L.pointCommGroup hc f
  let := L.grpObjOverMk
  have := isCommMonObj L hc
  let a : Over.mk f ⟶ Over.mk f := schemeHomOverToOverHom α
  let b : Over.mk f ⟶ Over.mk f := schemeHomOverToOverHom β
  refine ⟨U (k := K) (t := f) (L := 𝓛) h𝓛 b, U (k := K) (t := f) (L := 𝓛) h𝓛 (a * b),
    U (k := K) (t := f) (L := 𝓛) h𝓛 a, U (k := K) (t := f) (L := 𝓛) h𝓛 a⁻¹,
    U (k := K) (t := f) (L := 𝓛) h𝓛 (a ^ n * b), rfl, ?_, rfl, ?_, ?_,
    U_line_toNat (k := K) (t := f) (L := 𝓛) hA.smooth hA.proper (geometricallyConnected (f := f) hA) h𝓛 a b n⟩
  · change toSkeleton ((Scheme.Modules.pullback (a * b).left).obj 𝓛) = _
    rw [left_mul L hc]; rfl
  · change toSkeleton ((Scheme.Modules.pullback (a⁻¹).left).obj 𝓛) = _
    rw [left_inv L hc]; rfl
  · change toSkeleton ((Scheme.Modules.pullback (a ^ n * b).left).obj 𝓛) = _
    rw [left_zpow_mul L hc]; rfl

end LineA

section Main

variable [IsAlgClosed K] (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
  (g : ℕ) [SmoothOfRelativeDimension g f] (α β : SchemeHomOver f f) (hα : IsHom L α) (hβ : IsHom L β)

include hc hA hα hβ

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq_monoidalV2.EulerCharPolynomialPositive (supportedIn_top)
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero.MultiplicationIsogenyDegree (exists_orderedAffineCover)
theorem main :
    ∃ p : Polynomial ℚ, p.natDegree ≤ 2 * g ∧
      ∀ n : ℤ, ((L.endDegree (letI := L.pointCommGroup hc f; α ^ n * β) : ℕ) : ℚ) = p.eval (n : ℚ) := by
  let := L.pointCommGroup hc f

  obtain ⟨𝒦⟩ := exists_orderedAffineCover (f := f) hA.proper
  obtain ⟨𝓛, h𝓛, q, hq0, hq⟩ :=
    AbelianSchemePropertyBundle.exists_isInvertible_coeff_pos_forall_eulerChar_tensorPow_eq K f hA g 𝒦

  obtain ⟨u0, uab, ua, uai, -, hu0, huab, hua, huai, -, -⟩ := line_A L hc hA 𝓛 h𝓛 α β 0

  let N0 : A.Modules := (Scheme.Modules.pullback β.1).obj 𝓛
  have hN0 : Scheme.Modules.IsInvertible N0 := h𝓛.pullback β.1
  obtain ⟨N0i, hN0i, ⟨eN0⟩⟩ := hN0.exists_tensor_inverse
  let NW : A.Modules := (Scheme.Modules.pullback (α * β).1).obj 𝓛 ⊗ N0i
  have hNW : Scheme.Modules.IsInvertible NW := (h𝓛.pullback _).tensor hN0i
  let N3 : A.Modules := (Scheme.Modules.pullback α.1).obj 𝓛 ⊗ (Scheme.Modules.pullback (α⁻¹).1).obj 𝓛
  have hN3 : Scheme.Modules.IsInvertible N3 := (h𝓛.pullback _).tensor (h𝓛.pullback _)
  let Lf : Fin 3 → A.Modules := ![N0, NW, N3]
  have hLf : ∀ i, Scheme.Modules.IsInvertible (Lf i) := by
    intro i; fin_cases i
    · exact hN0
    · exact hNW
    · exact hN3
  have cN0 : toSkeleton N0 = u0.val := hu0.symm
  have cN0i : toSkeleton N0i = (u0⁻¹).val := by
    have h1 : toSkeleton N0 * toSkeleton N0i = 1 := by
      rw [← FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2.MultivariateSnapper.cls_tensor, ← FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2.MultivariateSnapper.cls_unit]; exact toSkeleton_eq_toSkeleton_iff.mpr ⟨eN0⟩
    rw [cN0] at h1
    exact (Units.inv_eq_of_mul_eq_one_right h1).symm
  have cNW : toSkeleton NW = uab.val * (u0⁻¹).val := by
    change toSkeleton ((Scheme.Modules.pullback (α * β).1).obj 𝓛 ⊗ N0i) = _
    rw [FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2.MultivariateSnapper.cls_tensor, cN0i, huab]
  have cN3 : toSkeleton N3 = ua.val * uai.val := by
    change toSkeleton ((Scheme.Modules.pullback α.1).obj 𝓛 ⊗ (Scheme.Modules.pullback (α⁻¹).1).obj 𝓛) = _
    rw [FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2.MultivariateSnapper.cls_tensor, hua, huai]

  have hunit := Scheme.Modules.isInvertible_unit A
  have : IsProper f := hA.proper
  obtain ⟨P, hPdeg, hP⟩ :=
    OModulePresheaf.exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq f 𝒦 (𝟙_ A.Modules)
      (OModulePresheaf.isCoherent_ofModules_of_locallyTrivial f _ hunit.1)
      (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial f _ hunit.1)
      ⊤ (supportedIn_top f _) g (krullDim_top_le f g) Lf hLf

  have key : ∀ (n : ℤ) (m : ℕ),
      ((OModulePresheaf.ofModules f (((Scheme.Modules.pullback (α ^ n * β).1).obj 𝓛).tensorPow m)).eulerChar 𝒦 : ℚ)
        = (lineSubst P n ((n * (n - 1) / 2 : ℤ) : ℚ)).eval (m : ℚ) := by
    intro n m
    obtain ⟨v0, vab, va, vai, vγ, hv0, hvab, hva, hvai, hvγ, hline0⟩ := line_A L hc hA 𝓛 h𝓛 α β n

    have e0 : v0 = u0 := Units.ext (hv0.trans hu0.symm)
    have eab : vab = uab := Units.ext (hvab.trans huab.symm)
    have ea' : va = ua := Units.ext (hva.trans hua.symm)
    have eai : vai = uai := Units.ext (hvai.trans huai.symm)
    rw [e0, eab, ea', eai] at hline0
    have hline := congrArg (fun u : (Skeleton A.Modules)ˣ => u.val ^ m) hline0
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul] at hline
    rw [hvγ, ← cN0, ← FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2.MultivariateSnapper.cls_tensorPow, ← mul_pow, ← mul_pow, ← mul_pow, ← cNW, ← cN3] at hline

    let ea : Fin 3 → ℕ := ![m, n.toNat * m, c2 n * m]
    let eb : Fin 3 → ℕ := ![0, (-n).toNat * m, 0]
    have hprod : toSkeleton (((Scheme.Modules.pullback (α ^ n * β).1).obj 𝓛).tensorPow m) *
        ∏ i, toSkeleton (Lf i) ^ eb i = ∏ i, toSkeleton (Lf i) ^ ea i := by
      simp only [Fin.prod_univ_three, ea, eb, Lf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, pow_zero, one_mul, mul_one]
      simpa only [mul_assoc] using hline
    have hχ := hP ea eb _ hprod
    rw [FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2.MultivariateSnapper.eulerChar_congr f (λ_ (((Scheme.Modules.pullback (α ^ n * β).1).obj 𝓛).tensorPow m))] at hχ
    rw [hχ, lineSubst_eval]
    congr 2
    funext i; fin_cases i
    · simp [ea, eb]
    · simp only [ea, eb, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_mul]
      have h1 : ((n.toNat : ℤ) : ℚ) - (((-n).toNat : ℤ) : ℚ) = (n : ℚ) := by
        rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
      rw [Int.cast_natCast, Int.cast_natCast] at h1
      rw [← h1]; ring
    · simp only [ea, eb, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.cast_mul, Nat.cast_zero, sub_zero]
      have h2 : ((c2 n : ℕ) : ℚ) = ((n * (n - 1) / 2 : ℤ) : ℚ) := by
        rw [← c2_cast n, Int.cast_natCast]
      rw [h2]

  have hdeg : ∀ n : ℤ, (topCoeff P g).eval (n : ℚ) = (L.endDegree (α ^ n * β) : ℚ) * q.coeff g := by
    intro n
    have hh : ((n * (n - 1) / 2 : ℤ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
      rw [Int.cast_div (Int.even_mul_pred_self n).two_dvd (by norm_num)]
      push_cast; ring
    rw [topCoeff_eval, ← hh]
    exact RelativeGroupLaw.coeff_eq_endDegree_mul_coeff_of_forall_eulerChar_tensorPow_eq K f L hA g 𝒦 𝓛 h𝓛
      (α ^ n * β) (fun {T} t x y => isHom_zpow_mul L hc hα hβ n T t x y) _ q (key n) hq
  have hq0' : q.coeff g ≠ 0 := ne_of_gt hq0
  refine ⟨Polynomial.C (q.coeff g)⁻¹ * topCoeff P g, ?_, fun n => ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_topCoeff_le P g)
  · rw [Polynomial.eval_mul, Polynomial.eval_C, hdeg n]
    field_simp

end Main

end OneParameterDegree
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle.OneParameterDegree"

theorem _root_.GoodReductionJacobian.RelativeGroupLaw.exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (α β : SchemeHomOver f f)
    (hα : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) α =
        L.mul t (NeronModelInfra.schemeHomOverComp x α) (NeronModelInfra.schemeHomOverComp y α))
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β)) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ 2 * g ∧
      ∀ n : ℤ,
        ((L.endDegree (letI := L.pointCommGroup hc f; α ^ n * β) : ℕ) : ℚ) = p.eval (n : ℚ) :=
  OneParameterDegree.main L hc hA g α β (fun T t x y => hα t x y) (fun T t x y => hβ t x y)

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle.OneParameterDegree"
end S_GoodReductionJacobian_RelativeGroupLaw_exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle
end FermatProofs
