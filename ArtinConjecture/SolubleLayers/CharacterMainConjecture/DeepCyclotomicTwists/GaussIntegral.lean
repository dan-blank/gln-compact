import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDefs
import ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.StationaryPhase
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
namespace ArtinSoluble.C.Deep
open PadicHodge Rec Filter
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K)

namespace GaussIntegralPhase₂
open IsUltrametricDist

theorem norm_prod_sub {F ι : Type} [NormedField F] [IsUltrametricDist F] (s : Finset ι) {x : ι → F} {r : ℝ} (r1 : r ≤ 1) (h : ∀ i, ‖x i‖ ≤ r) :
    ‖∏ i ∈ s, (1 + x i) - 1 - ∑ i ∈ s, x i‖ ≤ r * r := by
  induction s using Finset.cons_induction with
  | empty => simp [mul_self_nonneg]
  | cons i s _ ih =>
    have a := (norm_mul_le_of_le ((h i).trans r1) ih).trans_eq (one_mul _)
    have b := norm_mul_le_of_le (h i) (norm_sum_le_of_forall_le_of_nonneg (s := s) ((norm_nonneg _).trans (h i)) fun j _ => h j)
    refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_max _ _).trans (max_le ih ((norm_add_le_max _ _).trans (max_le a b))))
    rw [Finset.prod_cons, Finset.sum_cons]; ring

end GaussIntegralPhase₂

end ArtinSoluble.C.Deep
