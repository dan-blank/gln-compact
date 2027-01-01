import GaussianModel.AllRanks.Values.Rank.Main
import GaussianModel.AllRanks.ShtukaField.Legs
import GaussianModel.AllRanks.VarietyProperties.Positivity

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Far Place FarHeightComposite Lower
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

namespace Setting

theorem scalarlike (𝓖 : Setting L n) (ψ) : IsBoundedSelfAgreeing (listed (heights 𝓖.sights)) (hyperfilter ℕ) (𝓖.u ψ) := by
  refine ⟨fun i => InvertibleMatrixClass.over_top, ?_, fun b => ?_⟩
  · choose b h using fun j => 𝓖.isUnits.bounded (listed_mem j) ψ
    obtain ⟨B, l⟩ := Finite.exists_le b
    exact ⟨B, fun j => (h j).mono (l j)⟩
  refine (forall_heights (P := fun h => h.matrixSizes.Agree _ _ _)).2 (fun s m => ?_) _ (listed_mem b)
  have a := (𝓖.agrees m ψ).mono_left Nat.hyperfilter_le_atTop
  exact s.agree_of_gap a a

end Setting
end Grand
