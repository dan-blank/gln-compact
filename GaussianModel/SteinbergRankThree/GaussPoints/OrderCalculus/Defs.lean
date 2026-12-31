import GaussianModel.SteinbergRankThree.GaussPoints.MultiplicityLaws
import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {I : Type*}

def Fibre.HasPackings (B : Fibre k) : Prop :=
  ∀ (ι : Type) [Finite ι] [Nonempty ι], ∃ Φ : F.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ IsPacking (B.c Φ)

def Fibre.Isolated (B : Fibre k) (a b : Letters F) (s : Finset I) (g : I → B.Arc → ℝ≥0∞) : Prop := ∃ (e : _) (G : I → B.Arc → ℝ≥0∞),
  B.Order a e ∧ (s : Set I).Pairwise (fun i j => G i ⊓ G j = 0) ∧ ∀ i ∈ s, B.Order b (G i) ∧ g i ≤ e ∧ ∀ w, g i w ≠ 0 → e w ≤ G i w

variable [Complete F] {V : Hodge.Variety F} (M : Multiplicity V)

variable {B : Fibre V.const} (l : Filter B.Rat) (A : F.Sub Unit) (δ : ℝ)

end SteinbergRankThree.Gauss
