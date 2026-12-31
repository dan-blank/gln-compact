import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

structure FrobeniusModel (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] where
  s : ℕ
  s_pos : 0 < s
  pi : ConstantPreservingAut₃ k F
  const : ∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s))
  gen : IntermediateField.adjoin k {x : F | pi.σ x = x} = ⊤
  P0 : HPlace k F
  P0_rat : HPlace.push pi P0 = P0

namespace FrobeniusModel

variable {q : ℕ} (m : FrobeniusModel q k F)

def Q : ℕ := q ^ m.s

def IsRat (D : HDiv k F) : Prop := HDiv.push m.pi D = D

end FrobeniusModel

end

end O
end PadicSections
