import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf map_apply_ofAdd_eq_conj_of_one continuous_hom_padicInt_ext_one)

theorem map_rel_eq_prod_of_commGroup {D R : Type} [Group D] [CommGroup R] {g n : ℕ} (κ : D →* R) (a b : Fin g → D) (c : Fin n → D) : κ (CuspidalExtension.rel a b c) = ∏ i, κ (c i) := by
  rw [CuspidalExtension.map_rel]; simp [CuspidalExtension.rel, List.prod_ofFn]

end ProPGrothendieck.OrbifoldSurfaceGroup
