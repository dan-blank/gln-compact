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

end Frames

section Places

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def EmbeddingCompositum₃ (ι τ : F →+* L) : IntermediateField ℚ L := ι.toRatAlgHom.fieldRange ⊔ τ.toRatAlgHom.fieldRange

def EmbeddingCompositum₃.left (ι τ : F →+* L) : F →+* EmbeddingCompositum₃ ι τ :=
  ι.codRestrict (EmbeddingCompositum₃ ι τ) (fun a => (le_sup_left : ι.toRatAlgHom.fieldRange ≤ EmbeddingCompositum₃ ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

def EmbeddingCompositum₃.right (ι τ : F →+* L) : F →+* EmbeddingCompositum₃ ι τ :=
  τ.codRestrict (EmbeddingCompositum₃ ι τ) (fun a => (le_sup_right : τ.toRatAlgHom.fieldRange ≤ EmbeddingCompositum₃ ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

end Places

end

end IsogenyEstimate.F
