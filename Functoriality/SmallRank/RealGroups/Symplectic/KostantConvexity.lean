import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Rayleigh
section
open Matrix Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {n : ℕ}
theorem abel (N : ℕ) : ∀ (α β : Fin N → ℝ) (c : ℝ), 0 ≤ c → Antitone α → (∀ i, c ≤ α i) →
    (∀ j, ∑ i ∈ Iic j, β i ≤ 0) → ∑ i, α i * β i ≤ c * ∑ i, β i := by
  induction N with
  | zero => simp
  | succ N ih =>
    intro α β c c0 h1 h2 h3
    have a := ih (fun i => α i.castSucc) (fun i => β i.castSucc) (α (Fin.last N)) (c0.trans (h2 _))
      (fun i j h => h1 (Fin.castSucc_le_castSucc_iff.2 h)) (fun i => h1 (Fin.le_last _)) fun j => by
        have := h3 j.castSucc
        rwa [← Fin.map_castSuccEmb_Iic, sum_map] at this
    have b := h3 (Fin.last N)
    rw [show Iic (Fin.last N) = univ from Iic_top] at b
    have := mul_le_mul_of_nonpos_right (h2 (Fin.last N)) b
    rw [Fin.sum_univ_castSucc] at this
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := β)]
    linarith
end WhittakerFunctionals
end
end
