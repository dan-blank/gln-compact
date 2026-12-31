import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements
import AnabelianGeometry.Foundations.Algebra.SparseExponentFamilies.CommonMultiple

namespace PadicSections
namespace G
namespace AdaptedBasisExistence

open LevelCasts SparseExponentFamily

theorem reindex {R : Type} [AddCommMonoid R] {r : ℕ} (T : Finset (Fin r)) (g : Fin r → R)
    (hg : ∀ i, i ∉ T → g i = 0) :
    ∑ i, g i = ∑ k : Fin T.card, g (T.equivFin.symm k : Fin r) := by
  rw [(Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => hg i hi)).symm,
    ← Finset.sum_coe_sort T]
  exact (Equiv.sum_comp T.equivFin.symm (fun x => g x)).symm

end AdaptedBasisExistence

end G
end PadicSections
