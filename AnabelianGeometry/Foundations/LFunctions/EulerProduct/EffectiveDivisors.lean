import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.NonOrdinaryPoint
import ForMathlib.Compatibility.MemLp

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

namespace EulerProductCoefficients

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def phi {I : Type} (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z}) (D : I →₀ ℕ) : B.HDiv ka K :=
  Finsupp.mapDomain (fun i => (e i).1) (Finsupp.mapRange (fun m : ℕ => (m : ℤ)) (by simp) D)

theorem phi_inj {I : Type} (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z}) :
    Function.Injective fun i => (e i).1 := Subtype.val_injective.comp e.injective

theorem phi_apply {I : Type} (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z}) (D : I →₀ ℕ) (i : I) :
    phi Z e D (e i).1 = D i := by
  unfold phi
  rw [Finsupp.mapDomain_apply_of_injective (phi_inj Z e), Finsupp.mapRange_apply]

end EulerProductCoefficients
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
