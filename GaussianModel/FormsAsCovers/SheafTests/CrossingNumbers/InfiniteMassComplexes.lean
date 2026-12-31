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
set_option linter.unusedSectionVars false
variable {E E' E'' : Big 𝔸 R} {M M' M'' : IsomorphismClass 𝔸 R}

def mk (X : 𝔸.Large R) : Big 𝔸 R := Quotient.mk _ X

theorem mk_eq : mk X = mk Y ↔ Nonempty (X ≅ Y) := Quotient.eq

theorem exists_mk (E : Big 𝔸 R) : ∃ X, mk X = E := Quotient.exists_rep E

def twist (g : G) : Big 𝔸 R → Big 𝔸 R := Quotient.map (𝔸.twist R g).obj fun _ _ => Nonempty.map (Functor.mapIso _)

def cone (y : Form 𝒜) (E : Big 𝔸 R) : Big 𝔸 R := twist (-y.g) <| Quotient.map (fun X : 𝔸.Large R => Descent.cone (X.times y.cen y.g))
  (fun _ _ => Nonempty.map fun e => (coneCongr e ((𝔸.twist R y.g).mapIso e) (comp_times _).symm).symm) E

def Ext (E E' E'' : Big 𝔸 R) : Prop := ∃ X Y Z, mk X = E ∧ mk Y = E' ∧ mk Z = E'' ∧ IsExt X Y Z

def of (M : IsomorphismClass 𝔸 R) : Big 𝔸 R := mk M.out.obj

theorem ext_mk : (mk X).Ext (mk Y) (mk Z) ↔ IsExt X Y Z :=
  ⟨fun ⟨_, _, _, a, b, c, t⟩ => t.of_iso (mk_eq.1 a).some (mk_eq.1 b).some (mk_eq.1 c).some, fun t => ⟨_, _, _, rfl, rfl, rfl, t⟩⟩

theorem Ext.twist (g : G) : E.Ext E' E'' → (E.twist g).Ext (E'.twist g) (E''.twist g) := by
  rintro ⟨X, Y, Z, rfl, rfl, rfl, t⟩; exact ext_mk.2 (t.map (𝔸.twist R g))

theorem Ext.cone (y : Form 𝒜) : E.Ext E' E'' → (E.cone y).Ext (E'.cone y) (E''.cone y) := by
  rintro ⟨X, Y, Z, rfl, rfl, rfl, t⟩; exact (ext_mk.2 (ext_times y t)).twist _

end Big

open Big
variable [NeZero r] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) [Algebra ℚ R] {E : Big 𝔸 R} {M : IsomorphismClass 𝔸 R} {z Ω D : P → ℝ}

end FormsAsCovers.Tests.Cox
