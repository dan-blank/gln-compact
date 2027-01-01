import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Main
import GaussianModel.FormsAsCovers.SheafTests.Complexes.Main

noncomputable section
namespace FormsAsCovers.Tests.Cox
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Mods
open RamanujanBound.Descent (coneCongr coneMap ext_comp)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [Module ℝ G] {R : Type} [Ring R] [BigLength R] {g g' : G} {y y' : Form 𝒜} {X Y Z : 𝔸.Large R}

variable (𝔸 R) in
def Big : Type 1 := Quotient (isIsomorphicSetoid (𝔸.Large R))

namespace Big
variable {E E' E'' : Big 𝔸 R} {M M' M'' : IsomorphismClass 𝔸 R}

def mk (X : 𝔸.Large R) : Big 𝔸 R := Quotient.mk _ X

def twist (g : G) : Big 𝔸 R → Big 𝔸 R := Quotient.map (𝔸.twist R g).obj fun _ _ => Nonempty.map (Functor.mapIso _)

def Ext (E E' E'' : Big 𝔸 R) : Prop := ∃ X Y Z, mk X = E ∧ mk Y = E' ∧ mk Z = E'' ∧ IsExt X Y Z

def of (M : IsomorphismClass 𝔸 R) : Big 𝔸 R := mk M.out.obj

end Big

open Big
variable [NeZero r] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) [Algebra ℚ R] {E : Big 𝔸 R} {M : IsomorphismClass 𝔸 R} {z Ω D : P → ℝ}

end FormsAsCovers.Tests.Cox
