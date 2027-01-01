import ArtinConjecture.SolubleLayers.Lagrangians.SecondIdentityFromFirst
import ArtinConjecture.SolubleLayers.ZetaCocycles.Measure
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinSoluble.T.KatzSeriesTwists
open Filter Iwasawa Topology Z
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {G A ι : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing A]

def padicAlgClToUltrapower : PadicAlgCl p →+* Ultra ℂ_[p] := (algebraMap ℂ_[p] _).comp (algebraMap _ ℂ_[p])

local instance fin [IsTopologicalGroup G] [CompactSpace G] (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) := .ofFinite _

variable (μ : (G → PadicAlgCl p) →ₛₗ[padicAlgClToUltrapower (p := p)] Ultra ℂ_[p])

variable {μ} (bd : ∀ F, Continuous F → (∀ g, ‖F g‖ ≤ 1) → ‖μ F‖ ≤ 1)

end ArtinSoluble.T.KatzSeriesTwists
