import AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.HomothetyRigidity

noncomputable section

universe u

open Filter Topology

namespace PadicSections
namespace H

instance tFact19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

variable {A : Type} [AddCommGroup A]

abbrev TCp : Type := PadicAlgCl 19

end H
end PadicSections

end
