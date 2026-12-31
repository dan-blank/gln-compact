import Mathlib
import AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Statements
import AnabelianGeometry.Foundations.TraceFormula.OrbitDeterminant.ValuesAtPlaces

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B HR

def placeFrobeniusPerm {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) :
    Equiv.Perm (HPlace k F) :=
  ⟨HPlace.push s, HPlace.push s.inv, HPlace.inv_push s, HPlace.push_inv s⟩
