import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.ValuationComparison

noncomputable section

namespace PadicSections
namespace G
namespace PlaceImageUnderTowerAut

open B ValuationSubringComparison

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {l : ℕ} {S : Set (HPlace k L)}

def push (ph : twT k L A l S ≃+* twT k L A l S)
    (hcs : ∀ c : k, ∃ c' : k, ph.symm (algebraMap L _ (algebraMap k L c)) =
      algebraMap L _ (algebraMap k L c')) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap ph.symm.toRingHom, fun h => W.2.1 (by
      rw [eq_top_iff]
      intro x _
      have : ph x ∈ W.1.comap ph.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this),
    fun c => by
      obtain ⟨c', h⟩ := hcs c
      rw [ValuationSubring.mem_comap]
      change ph.symm _ ∈ W.1
      rw [h]; exact W.2.2 c'⟩

end PlaceImageUnderTowerAut
end G
end PadicSections
