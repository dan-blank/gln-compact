import Mathlib
import AnabelianGeometry.Foundations.Valuations.GaussValuation.Factorization
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

theorem place_eq_of_overPt {k : Type} [Field k] (x : Option k) (V V' : HPlace k (RatFunc k))
    (h : OverPt x V) (h' : OverPt x V') : V = V' := by
  obtain ⟨o, rfl⟩ := RatFuncValuations.pl_surjective₃ V
  obtain ⟨o', rfl⟩ := RatFuncValuations.pl_surjective₃ V'
  rw [overPt_iff_eq_pointToPlace] at h h'
  rw [h, h']

end HR
end G
end PadicSections
