import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings

noncomputable section

namespace PadicSections
namespace G
namespace LA

open HR B GenusOneLevelSubgroup

section IsCuspLayerTriple

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n l M : ℕ}

def IsCuspLayerTriple (S : Fin n → HPlace k L) (i : Fin n) (lam : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod M))
    (W : towerPlace k L A l (Set.range S)) (T : Tri k (kernelFixedField₂ lam) (Fin 2 → ZMod M)) : Prop :=
  Continuous lam ∧ Function.Surjective lam ∧
  (∀ W' : towerPlace k L A l (Set.range S), twOverSet k L (Set.range S) _ W'.1 → twStab W' ≤ lam.ker) ∧
  IsFreeGenusOneAction l (lb0 M) (lb1 M) (lb2 M) T ∧
  (∀ (σ : towerGaloisGroup₂ k L A l (Set.range S)) (x : kernelFixedField₂ lam),
    ((T.tr (lam σ) x : kernelFixedField₂ lam) : twT k L A l (Set.range S)) = σ x) ∧
  twOverSet k L {S i} _ W.1 ∧ IsLayerPlaceUnder lam W T.O

end IsCuspLayerTriple

end LA
end G
end PadicSections
