import GaussianModel.RankTwo.Multipliers.Tails.FatPoint
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.LineBundleJets

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails

variable {K : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ}

@[simps] def MovingFatPoint.points (T : MovingFatPoint O B u) : Points (K.scaled u) :=
  ⟨fun n => (T.probe n).pt (T.mass_pos n), fun n => (T.probe n).jets, fun n _ _ c _ => (T.probe n).jets_sys c⟩

@[simp] theorem MovingFatPoint.points_jets (T : MovingFatPoint O B u) : T.points.jets = T.jets := rfl

theorem MovingFatPoint.Line.good {T : MovingFatPoint O B u} {X} (x : T.Line X) : T.points.Good X :=
  ⟨fun _ e => by filter_upwards [x.rational.over, x.eventually_excess_value₂ e] with n o h using ⟨o, h _ _ _⟩, x.rational_jets⟩

end RankTwoForms
