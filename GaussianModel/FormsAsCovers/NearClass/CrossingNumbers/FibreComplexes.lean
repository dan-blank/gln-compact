import GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.DegreeFormula

namespace FormsAsCovers.Near.Cross
open Filter Tests Tests.Space Tests.Sheaves
open MvPolynomial (X)
variable {P : Type} {Y : Space P} {U W z Ω : P → ℝ}

theorem restricts_todd_of_cone_eq {T : Sheaves P} {F : T.Formal Ω} {O} (on : T.LiesOn z O) (e : F.cone z = T.cone W O) :
    Restricts F z W (T.todd W) (T.todd z) O := ⟨on, fun _ _ _ => by rw [Formal.res_apply, res_apply, e, act_comm]⟩

end FormsAsCovers.Near.Cross
