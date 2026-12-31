import GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Complexes
import GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.ComplexLimits

noncomputable section
namespace FormsAsCovers.Boundary.Tower
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Big
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp)
open Filter Topology Real
open scoped NNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r}

abbrev mulBy {R : Type} [Ring R] [BigLength R] (y : Form 𝒜) (M : 𝔸.Mod R) : M ⟶ (tw y.g).obj M := ObjectProperty.homMk (M.obj.times y.cen y.g)

variable {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)]

end FormsAsCovers.Boundary.Tower
