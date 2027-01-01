import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.UniversalTwists
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

namespace ArtinSoluble.R.Main

open IsLocalRing Iwasawa Topology

variable {p : ℕ} [Fact p.Prime] {A B ι G : Type} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]
  [CommGroup G] [TopologicalSpace G] {S Z : Set (Place p)} 

variable [IsLocalRing A]

theorem isCont_univChar [IsFiniteZpModule p G] [PComplete p A] :
    IsCont (Iwasawa A G) fun g => (univChar A G g : Iwasawa A G) := by
  refine isCont_char_iff.2 fun n => ?_
  obtain ⟨U, hU⟩ := adicCont_univChar G (maximalIdeal A) (PComplete.mem_maximalIdeal p A) n
  rw [Iwasawa.maximalIdeal_eq]
  exact Filter.mem_of_superset U.mem_nhds_one hU

variable [IsAdicComplete (maximalIdeal A) A]

variable [IsNoetherianRing A]

end ArtinSoluble.R.Main
