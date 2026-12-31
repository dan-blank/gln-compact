import GaussianModel.SteinbergRankThree.Generation.LeafTests

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Half Filter Function
open scoped NNReal MatrixGroups

variable [Datum] {m : ℕ} (t : Fin m → Plot)

structure Patch where
  test : Fin 2 ↪ Fin m
  (radius order : ℕ)
  apart : ℝ≥0
  solves : Solves (fun k => t (test k)) radius order apart

end SteinbergRankThree.CoordinateGeneration
