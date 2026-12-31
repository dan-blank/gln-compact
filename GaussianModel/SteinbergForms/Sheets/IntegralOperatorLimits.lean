import GaussianModel.SteinbergRankThree.Labels.RescaledLimit.OperatorLimits
import GaussianModel.SteinbergRankThree.Adic.BoundedOperators
import GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Limit

variable {I : Type} {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {S : Set Site}

variable (I K) in
def terms : Subring (I → Bop K) where
  carrier := {a | (∀ i, Divisible 0 (a i).val) ∧ ∃ S : Set Site, S.Countable ∧ ∀ i, (a i).On S}
  zero_mem' := ⟨fun _ => .zero, ∅, by simp⟩
  one_mem' := ⟨fun _ => .one, ∅, by simp⟩
  neg_mem' := fun ⟨h, S, s, o⟩ => ⟨fun i => (h i).neg, S, s, fun i => (o i).neg⟩
  add_mem' := fun ⟨h, S, s, o⟩ ⟨k, T, t, p⟩ => ⟨fun i => (h i).add (k i), S ∪ T, s.union t, fun i =>
    ((o i).mono Set.subset_union_left).add ((p i).mono Set.subset_union_right)⟩
  mul_mem' := fun ⟨h, S, s, o⟩ ⟨k, T, t, p⟩ => ⟨fun i => by simpa using (h i).mul (k i), S ∪ T, s.union t, fun i =>
    ((o i).mono Set.subset_union_left).mul ((p i).mono Set.subset_union_right)⟩

instance (a : terms I K) : HasLim fun i => (Bop.val (a.1 i)).graph := let ⟨_, s, o⟩ := a.2.2; .of_on s o

variable (V : ValuedPow 𝒰 1 K) (a : terms I K)

theorem exists_limOp : ∃ b : Bop V.K, HasOperatorLimit₂ V (fun i => Bop.val (a.1 i)) (Bop.val b) ∧ Divisible 0 (Bop.val b) :=
  let ⟨_, s, o⟩ := a.2.2
  let ⟨b, h⟩ := exists_to_zero V (.of_forall fun _ => one_pos) s (.of_forall o) fun _ p => .of_forall fun i => (a.2.1 i).near p
  ⟨.mk b ⟨0, h.2⟩, h⟩

def limOp : terms I K →+* Bop V.K :=
  have t (a) := (exists_limOp V a).choose_spec.1
  { toFun a := (exists_limOp V a).choose
    map_one' := Bop.ext ((t 1).unique .one (.of_forall fun _ => rfl))
    map_zero' := Bop.ext ((t 0).unique .zero (.of_forall fun _ => rfl))
    map_mul' a b := Bop.ext ((t _).unique ((t a).mul (t b)) (.of_forall fun _ => rfl))
    map_add' a b := Bop.ext ((t _).unique ((t a).add (t b)) (.of_forall fun _ => rfl)) }

attribute [irreducible] limOp

end SteinbergForms.Sheets
