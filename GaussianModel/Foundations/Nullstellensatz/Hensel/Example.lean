import GaussianModel.Foundations.Nullstellensatz.RoughLabels.Cocycle
import GaussianModel.Foundations.Nullstellensatz.Symmetry.CompactLieGroups
import GaussianModel.Foundations.Galois.CompactGaloisGroups.Main

namespace GaussianFoundations.Nullstellensatz.Hensel
open Galois Set Metric

theorem noSmallSubgroups_unitary {n : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : NoSmallSubgroups G :=
  (MatrixGroup.ofUnitary G.subtype continuous_subtype_val Subtype.val_injective).noSmallSubgroups

open scoped Matrix.Norms.Frobenius in
example (B : TheoremB) {n : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) [CompactSpace G] (x y : G) : dist x y = ‖x.1.1 - y.1.1‖ := by
  borelize ↥G
  have := @B G _ _ (inferInstanceAs (IsTopologicalGroup G)) ‹_› _ ‹_› (noSmallSubgroups_unitary G)
  exact dist_eq_norm x.1.1 y.1.1

end GaussianFoundations.Nullstellensatz.Hensel
