import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.DeepJetRank.VanishingFunctions
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PassiveFactor.Basic
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Basic

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam Cuts Filter Topology Function MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T : DisjointFramings K (Fin 4)} {g : G} {p : Hs} {ψ : Fin 4 → Profile 𝔾}
  {f : T.label.Fun} {a : Fin 4} {τ η : ℝ} {M X Z : K.Sub Unit} {Y : Set G} {δ : Dˣ} {Φ : T.label.End} {α β : Profile 𝔾}

local instance : LocallyFree 𝔾 Gt := (fun H : HaarGroup => (inferInstance : LocallyFree H H)) 𝔾

variable (n : T.IsNode p δ η Φ) (z : IsPassiveFactor T Z) (m : M ≤ T.source.space) (o : 0 < η) (l : (ψ 0).peak ≤ τ) (i : (ψ 3).Inside β)
include n z m o l i

end SteinbergRankThree.Rotations
