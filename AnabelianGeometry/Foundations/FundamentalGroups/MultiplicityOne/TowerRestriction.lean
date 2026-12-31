import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.PeriodicPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.GroupProperties
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Existence
import AnabelianGeometry.Foundations.FundamentalGroups.RootOrientation.OnePointLemmas
import AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.ConjugationAutomorphism

noncomputable section
namespace PadicSections
namespace G
namespace TowerRestrictionLift
open B FrattiniFrame MultiplicityOne₂

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem lift {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph)
    (ph' : twT k L A l S ≃+* twT k L A l S)
    (h : ∀ a : L, ph' (algebraMap L _ a) = ph (algebraMap L _ a)) :
    ∃ δ : towerGaloisGroup₂ k L A l S, ph' = ph.trans δ.toRingEquiv := by
  refine ⟨AlgEquiv.ofRingEquiv (f := ph.symm.trans ph') fun a => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hph.2.2.1 a
    show ph' (ph.symm (algebraMap L _ a)) = algebraMap L _ a
    rw [hb, h b, ← hb, RingEquiv.apply_symm_apply]
  · refine RingEquiv.ext fun x => ?_
    show ph' x = ph' (ph.symm (ph x))
    rw [RingEquiv.symm_apply_apply]

end TowerRestrictionLift

end G
end PadicSections
