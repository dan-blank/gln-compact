import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.LogarithmMatrixZeroBlocks
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.WeightExistence

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.F
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G]

omit [Pf G] in
theorem padicInt_hom_apply_ofAdd (l : G →* Multiplicative ℤ_[p]) (cl : Continuous l) (c : Multiplicative ℤ_[p] →ₜ* G) (t : ℤ_[p]) : l (c (ofAdd t)) = ofAdd ((l (c (ofAdd 1))).toAdd * t) := by
  simpa using map_apply_ofAdd_eq_conj_of_one c (ContinuousMonoidHom.id _) l cl (l (c (ofAdd 1))).toAdd 1 (by simp) t

end ProPGrothendieck.RestrictedRamification.F
