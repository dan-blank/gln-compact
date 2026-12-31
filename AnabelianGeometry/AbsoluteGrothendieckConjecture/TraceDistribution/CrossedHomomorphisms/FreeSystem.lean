import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def levelTranslationAction (h n j : ℕ) :
    Multiplicative (levelQuotientGroup₂ p h n) →* MulAut (Multiplicative (levelQuotientGroup₂ p h n → ZMod (p ^ j))) where
  toFun g :=
    { toFun := fun f => Multiplicative.ofAdd fun q =>
        Multiplicative.toAdd f (q - Multiplicative.toAdd g)
      invFun := fun f => Multiplicative.ofAdd fun q =>
        Multiplicative.toAdd f (q + Multiplicative.toAdd g)
      left_inv := fun f => by simp
      right_inv := fun f => by simp
      map_mul' := fun f f' => rfl }
  map_one' := by
    refine MulEquiv.ext fun f => ?_
    simp
  map_mul' := fun g g' => by
    refine MulEquiv.ext fun f => ?_
    simp [sub_sub]

abbrev levelWreathProduct (h n j : ℕ) : Type :=
  SemidirectProduct (Multiplicative (levelQuotientGroup₂ p h n → ZMod (p ^ j))) (Multiplicative (levelQuotientGroup₂ p h n))
    (levelTranslationAction p h n j)

instance instFiniteLevelWreathProduct (h n j : ℕ) : Finite (levelWreathProduct p h n j) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
