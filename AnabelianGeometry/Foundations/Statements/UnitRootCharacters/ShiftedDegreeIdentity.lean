import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] {R : Type} [CommRing R] [Algebra k R]
structure DualNodeData (k L : Type) [Field k] [Field L] [Algebra k L] (m : ℕ) where
  (θ : L →ₐ[k] HahnSeries ℚ k) (z a₀ : B.HPlace k L) (g₀ : L) (E : B.HDiv k L) (n : ℕ) (ξ : Option (Fin n) → B.HPlace k L → L)
  (Γ : Option (Fin n) → Option (Fin m) → L) (A : Option (Fin n) → Option (Fin m) → Fin n → k)
variable (T : UnitRootTestData ka K k) (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m)
def DualNodeData.th (l : ℕ) (f : L) : HahnSeries ℚ R := Classical.epsilon fun y => ∀ r : ℚ, y.coeff r = algebraMap k R ((D.θ f).coeff ((Nat.card ka : ℚ) ^ l * r))
def DualNodeData.DualNodeMatrixEntry (γ : Fin T.m → R) (a : Option (Fin D.n)) (b : Fin D.n) : Polynomial R := Polynomial.X * Polynomial.C (algebraMap k R (D.A a none b) - ∑ i, D.A a (some i) b • γ i)
def DualNodeData.rr (γ : Fin T.m → R) (a : Option (Fin D.n)) : Polynomial R := a.elim (1 - Matrix.of fun a b => DualNodeData.DualNodeMatrixEntry T D γ (some a) b).det
  (Matrix.vecMul (DualNodeData.DualNodeMatrixEntry T D γ none) (1 - Matrix.of fun a b => DualNodeData.DualNodeMatrixEntry T D γ (some a) b).adjugate)
end
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
