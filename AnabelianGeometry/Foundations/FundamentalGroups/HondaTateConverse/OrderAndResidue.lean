import Mathlib
import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.Defs
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.IdeleDivisor

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PlaceOrderResidue

open B FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def placeOrder₄ (hF : IsFunField ka K) (V : HPlace ka K) (a : Kˣ) : ℤ :=
  (IdeleDivisorExistence.ord_ex hF V (a : K) a.ne_zero).choose

variable (hF : IsFunField ka K) (pi : HPlace ka K → Kˣ) (hpi : ∀ V, IsUnif V (pi V : K))

def nrm (V : HPlace ka K) (a : Kˣ) : Kˣ := a * pi V ^ (-(placeOrder₄ hF V a))

end PlaceOrderResidue
end G
end PadicSections
