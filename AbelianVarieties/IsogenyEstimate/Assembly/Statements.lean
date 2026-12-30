import AbelianVarieties.IsogenyEstimate.Core

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

structure Frame (W : WeierstrassCurve K) where
  e : Fin 3 → AlgebraicClosure K
  s : AlgebraicClosure K
  root : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0
  inj : Function.Injective e
  sq : s ^ 2 = e 1 - e 0

namespace Frame

variable (fr : Frame W)

def om : AlgebraicClosure K := fr.e 1 - fr.e 0

def lam : AlgebraicClosure K := (fr.e 2 - fr.e 0) / (fr.e 1 - fr.e 0)

def X (x : AlgebraicClosure K) : AlgebraicClosure K := (x - fr.e 0) / fr.om

def Y (x y : AlgebraicClosure K) : AlgebraicClosure K :=
  (y + (algebraMap K (AlgebraicClosure K) W.a₁ * x + algebraMap K (AlgebraicClosure K) W.a₃) / 2) /
    (fr.om * fr.s)

open Classical in
def pt : Pt W → (Leg fr.lam).toAffine.Point
  | .zero => 0
  | .some x y _ =>
    if h : (Leg fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then .some _ _ h else 0

def CyclicSubgroupTorsion (N : ℕ) (T : Pt W) (n : ℕ) : AddSubgroup (Leg fr.lam).toAffine.Point :=
  AddSubgroup.zmultiples (fr.pt ((N / n) • T))

def H : ℝ := hgt fr.lam + 1

end Frame

def yc {Om : Type*} [Field Om] {V : WeierstrassCurve.Affine Om} : V.Point → Om
  | .zero => 0
  | .some _ y _ => y

def TwoTorsionField (W : WeierstrassCurve K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (W.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure K))

instance TwoTorsionField.numberField {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    NumberField (TwoTorsionField W) := by
  have : FiniteDimensional K (TwoTorsionField W) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact { to_charZero := charZero_of_injective_algebraMap (algebraMap K (TwoTorsionField W)).injective
          to_finiteDimensional := Module.Finite.trans K (TwoTorsionField W) }

theorem Frame.e_mem (fr : Frame W) (i : Fin 3) : fr.e i ∈ TwoTorsionField W :=
  IntermediateField.subset_adjoin _ _ ((mem_rootSet).2
    ⟨Cubic.ne_zero_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial]), fr.root i⟩)

def Frame.lamInTwoTorsionField (fr : Frame W) : TwoTorsionField W :=
  ⟨fr.lam, div_mem (sub_mem (fr.e_mem 2) (fr.e_mem 0)) (sub_mem (fr.e_mem 1) (fr.e_mem 0))⟩

end Frames

section Places

def Cong {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (x y : E) : Prop :=
  Core.finitePlaceAbs w 2 = 1 ∧ Core.finitePlaceAbs w x = 1 ∧ Core.finitePlaceAbs w (1 - x) = 1 ∧ Core.finitePlaceAbs w (y - x) < 1

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def EmbeddingCompositum₃ (ι τ : F →+* L) : IntermediateField ℚ L := ι.toRatAlgHom.fieldRange ⊔ τ.toRatAlgHom.fieldRange

def EmbeddingCompositum₃.left (ι τ : F →+* L) : F →+* EmbeddingCompositum₃ ι τ :=
  ι.codRestrict (EmbeddingCompositum₃ ι τ) (fun a => (le_sup_left : ι.toRatAlgHom.fieldRange ≤ EmbeddingCompositum₃ ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

def EmbeddingCompositum₃.right (ι τ : F →+* L) : F →+* EmbeddingCompositum₃ ι τ :=
  τ.codRestrict (EmbeddingCompositum₃ ι τ) (fun a => (le_sup_right : τ.toRatAlgHom.fieldRange ≤ EmbeddingCompositum₃ ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

end Places

section Leaves

def Setting {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) (T : Pt W) : Prop :=
  0 < N ∧ addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, gal W σ T ∈ AddSubgroup.zmultiples T

def KernelPolyCoeffInTwoTorsionField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    Setting W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ i : ℕ,
      (KernelXPolynomial fr.lam (fr.CyclicSubgroupTorsion N T n)).coeff i ∈ TwoTorsionField W

def LegendreRadicalBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    Setting W N T → ∀ fr : Frame W,
      radAbc (TwoTorsionField W) fr.lamInTwoTorsionField ≤
        Real.log (2 * N) + 24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * fr.H + 20 * Real.log (2 * N))

def F1 : Prop := KernelPolyCoeffInTwoTorsionField ∧ LegendreRadicalBound

end Leaves

end

end IsogenyEstimate.F
