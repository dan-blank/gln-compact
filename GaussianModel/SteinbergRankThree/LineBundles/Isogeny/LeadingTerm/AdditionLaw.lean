import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.CopiesAlongMaps
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Lemmas
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.CommutingPoints

noncomputable section
namespace SteinbergRankThree.Isogeny.Leading
open GaussianFoundations Maass RankTwoForms Half Lam Bundles World MeasureTheory Filter Topology
open scoped NNReal

variable {B J P Γ H : Type}

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P]
  [MulAction Γ H] [Tate] (u v : Character P Γ)

variable [IsLamination P Γ H] {L : Label K P Γ H} {D : TwistData₂ K B J} {y : B → Character P Γ}

@[simps] def sourcePencil {a b : B} (n : a ≠ b) (s : ℤ) : Pencil B := ⟨false, a, b, 2 * s.toNat, n, by simp⟩

end SteinbergRankThree.Isogeny.Leading
