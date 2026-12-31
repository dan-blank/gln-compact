import GaussianModel.SteinbergRankThree.ConstantExtension.PrimeTransport
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.ArtinPullback
import GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ThetaCodeGraph

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Integers Maass Filter
open GaussianFoundations.Ideles (Place)

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z Z' : Flow} {N : Cover Θ Z} {F : Type} [Field F]
  [NumberField F] {div : Place F → L.Div} {A : Artin Z F}

namespace Arithmetic
variable (h : Arithmetic N A div)
include h

omit [Integers.Large L] in
theorem hasNumberFields : RayClassTheory.HasNumberFields Θ := h.fields.imp fun _ => And.left

theorem isTrue (index : A.group.index = Module.finrank ℚ F) : A.IsTrue N div := by
  have H : Weil.HasCodes div N := fun _ z => (h.codes z).imp fun _ m d => (m d).1
  have true := H.isTrue h.factors h.hasNumberFields
  have le : A.rel ≤ (H.artin h.factors h.hasNumberFields).rel := fun (z, c) r =>
    H.mem_rel _ _ (A.pos_eq r) fun _ n => (h.codes n).imp fun _ m => ⟨fun d => (m d).1, fun d => (m d).2 z c r⟩
  generalize H.artin h.factors h.hasNumberFields = B at true le
  have ge : B.group ≤ A.group := Subgroup.relIndex_eq_one.1 <| by
    have := Subgroup.relIndex_mul_index (show A.group ≤ B.group from Subgroup.map_mono le)
    rwa [index, true.index, Nat.mul_eq_right Module.finrank_pos.ne'] at this
  have eq : A.rel = B.rel := le.antisymm fun (z, c) r => by
    obtain ⟨d, s⟩ := A.mem_group.1 (ge (B.mem_group.2 ⟨c, r⟩))
    rwa [B.unique r (le s)]
  cases A; cases B; subst eq; exact true

end Arithmetic
end SteinbergRankThree.Constants
