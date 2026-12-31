import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ShiftedDegreeIdentity

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

structure FrobeniusShiftedData (k L κ F : Type) [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra κ F] (n m : ℕ) where
  (φ : F →ₐ[κ] F) (fr : B.HPlace κ F ≃ B.HPlace κ F) (up : B.HPlace k L → B.HPlace κ F) (θ : B.HPlace κ F) (r : F) (c : B.HDiv κ F) (w : L)
  (Γ : Option (Fin n) → Option (Fin m) → F) (A : Option (Fin n) → Option (Fin m) → Fin n → κ)
section
variable {ka K k L κ F : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] [Field κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]
  {R : Type} [CommRing R] [Algebra κ R] (T : UnitRootTestData ka K k) (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m) (M : FrobeniusShiftedData k L κ F D.n T.m)
def FrobeniusShiftedData.j (f : K) : F := algebraMap L F (algebraMap K L f)
def FrobeniusShiftedData.pt (l : ℕ) : B.HPlace κ F := M.fr.symm^[l] M.θ
def FrobeniusShiftedData.xi (a : Option (Fin D.n)) : B.HPlace κ F → F := a.elim (Pi.single (M.fr M.θ) 1) fun a => Function.extend M.up (fun x => algebraMap L F (D.ξ (some a) x)) 0
def FrobeniusShiftedData.G1 (γ : Fin T.m → R) (l : ℕ) : R := 1 + ∑ i, vl (FrobeniusShiftedData.pt T D M l) (FrobeniusShiftedData.j (L := L) (T.e i)) • γ i
end
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
