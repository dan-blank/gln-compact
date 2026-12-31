import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.FrobeniusConjugation
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.Lemmas
import AnabelianGeometry.Foundations.FundamentalGroups.UniformiserRoot.OnePlace

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveRootUnique

open B FrattiniFrame CompatibleAutomorphismTransport TowerTransport₂ StabilizerTransport CyclicSubgroupClosure ConjugacyStableCyclicCoset CanonicalGeneratorsOverPlace
open Pointwise

section ext

variable {k L A L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Field L']
  [Algebra k L'] [Field A'] [Algebra L' A']

theorem ext_ex {thK : k ≃+* k} {tr : L ≃+* L'} (hk : Compat thK tr) (hA : IsAlgClosed A)
    (hAl : Algebra.IsAlgebraic L A) (hA' : IsAlgClosed A') (hAl' : Algebra.IsAlgebraic L' A')
    (l : ℕ) {S : Set (HPlace k L)} {S' : Set (HPlace k L')} (hS : PlaceSetsCorrespond tr S S') :
    ∃ gh : twT k L A l S ≃+* twT k L' A' l S', Compat tr gh := by
  have : IsAlgClosure L A := ⟨hA, hAl⟩
  have : IsAlgClosure L' A' := ⟨hA', hAl'⟩
  have hL : Compat tr (IsAlgClosure.equivOfEquiv A A' tr) :=
    fun x => IsAlgClosure.equivOfEquiv_algebraMap A A' tr x
  exact ⟨tT hk hL l hS, compat_tT hk hL l hS⟩

end ext

end MarkedCurveRootUnique
end G
end PadicSections

end
