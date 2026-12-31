import ForMathlib.Compatibility02.Lemmas

open Topology

namespace GeneralLemmas

instance charZero_pi {ι : Type*} [Nonempty ι] {R : ι → Type*} [∀ i, AddMonoidWithOne (R i)]
    [∀ i, CharZero (R i)] : CharZero (∀ i, R i) :=
  ⟨fun _ _ h => Nat.cast_injective (R := R (Classical.arbitrary ι)) (congrFun h _)⟩

instance isAlgClosure_rat : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, inferInstance⟩

instance isGalois_normalClosure_rat (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    IsGalois ℚ (IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)) := by
  convert! IsGalois.normalClosure ℚ K (AlgebraicClosure ℚ)

end GeneralLemmas
