import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.QuotientDatum
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.GroupOfLifts

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneDeterminantLaw

open HR B GenusOneLevelSubgroup

section TriS

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n l M : ℕ}

def IsTwoCuspLayerTriple (S : Fin n → HPlace k L) (i j : Fin n)
    (lam : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod M))
    (W Ws : towerPlace k L A l (Set.range S)) (T : Tri k (kernelFixedField₂ lam) (Fin 2 → ZMod M)) : Prop :=
  Continuous lam ∧ Function.Surjective lam ∧
  (∀ W' : towerPlace k L A l (Set.range S), twOverSet k L (Set.range S) _ W'.1 → twStab W' ≤ lam.ker) ∧
  IsFreeGenusOneAction l (lb0 M) (lb1 M) (lb2 M) T ∧
  (∀ (σ : towerGaloisGroup₂ k L A l (Set.range S)) (x : kernelFixedField₂ lam),
    ((T.tr (lam σ) x : kernelFixedField₂ lam) : twT k L A l (Set.range S)) = σ x) ∧
  twOverSet k L {S i} _ W.1 ∧ IsLayerPlaceUnder lam W T.O ∧
  (i ≠ j → twOverSet k L {S j} _ Ws.1 ∧ IsLayerPlaceUnder lam Ws T.Q) ∧
  (i = j → l ≠ 2 → T.Q = T.O) ∧
  (i = j → l = 2 → CarriesPlace₂ (T.tr (Multiplicative.ofAdd (lb0 M))) T.O T.Q)

end TriS

end GenusOneDeterminantLaw
end G
end PadicSections
