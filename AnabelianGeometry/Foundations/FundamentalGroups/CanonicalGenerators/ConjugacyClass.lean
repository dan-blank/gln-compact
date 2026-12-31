import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.Part01
import AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.ConjugateStabilizers
import AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.CanonicalGeneratorConjugation
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorConjugacy

open B FrattiniFrame CanonicalInertiaGenerator

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem canonicalGenerator_conj₂ (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z) (W W' : towerPlace k L A l S)
    (g : towerGaloisGroup₂ k L A l S) (h : ∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1) :
    cw z W' = g * cw z W * g⁻¹ :=
  (canonical_inertia_generators k L A l S hb z hz W').1.unique (twCan_cw hb hz W')
    (twCanConj k L A l S hb z hz W W' g _ h (twCan_cw hb hz W))

end CanonicalGeneratorConjugacy
end G
end PadicSections
