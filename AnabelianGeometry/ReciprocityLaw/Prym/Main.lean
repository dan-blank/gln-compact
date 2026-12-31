import AnabelianGeometry.ReciprocityLaw.Layers.Main
import AnabelianGeometry.ReciprocityLaw.GoodReduction.Main
import AnabelianGeometry.ReciprocityLaw.Prym.ChevalleyWeil
import AnabelianGeometry.ReciprocityLaw.Prym.Join
import AnabelianGeometry.ReciprocityLaw.Prym.Lifting
import AnabelianGeometry.ReciprocityLaw.Prym.Motive
import AnabelianGeometry.ReciprocityLaw.Prym.Orbit
import AnabelianGeometry.ReciprocityLaw.Prym.Primes
import AnabelianGeometry.ReciprocityLaw.Prym.Rigid
import AnabelianGeometry.ReciprocityLaw.Prym.Separation
import AnabelianGeometry.ReciprocityLaw.Prym.Specialise
import AnabelianGeometry.ReciprocityLaw.Prym.TraceTransfer
import AnabelianGeometry.ReciprocityLaw.Prym.Untwisting


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym

theorem finiteRamification_of (density : Step.Density) (chebotarev : Step.Chebotarev)
    (abelian : Step.AbelianOfWeil) (jacobian : Reduction.ClassGroupLocal)
    (rational : Motives.RationalCombination) (semisimple : ProPGrothendieck.FW.F1) (tate : ProPGrothendieck.FW.F2) :
    FiniteRamification :=
  have good := Reduction.localGoodReduction jacobian
  finiteRamification_of_steps
    (primesExist_of layersExist density chebotarev (Reduction.goodReduction jacobian)) oneOrbit
    (motivicOfRamification density chebotarev abelian good rational semisimple tate)
    (rigidOfTails cyclicRigidity chevalleyWeil) specialisation untwisting
    (traceTransfer density chebotarev good) separation

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
