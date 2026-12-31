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
end
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
