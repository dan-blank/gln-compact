import GaussianModel.FormsAsCovers.Boundary.FormalSheaves.DegreeNorms
import GaussianModel.FormsAsCovers.SheafTests.Complexes.Main

noncomputable section
namespace FormsAsCovers.Boundary.Big
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Cox
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {E F : 𝔸.Large R} {y z : Form 𝒜}

abbrev on (y : Form 𝒜) (E : 𝔸.Large R) : 𝔸.Large R := cone (E.times y.cen y.g)

variable (𝔸 R) in
def Obj : Type 1 := Quotient (isIsomorphicSetoid (𝔸.Large R))

variable [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {l : Multiset (P → ℝ)} {g g' : G}

variable (M : 𝔸.Large R)

variable [NeZero r] [Algebra ℚ R] {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) {t : G} (pos : 0 ≤ K.ord t) (one : isFin _ (on (K.form t) M))

variable {K M reg}

end FormsAsCovers.Boundary.Big
