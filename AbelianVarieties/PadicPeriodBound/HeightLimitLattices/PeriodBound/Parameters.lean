import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.JetsAtTorsionPoints
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.GaloisAction
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.UltraproductIsomorphisms
import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.Matrices.TransvectionProducts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices.Sc
open AbcFoundations HCone MumfordTateTateForms

structure Num (l e ρ c₀ δ I : ℕ) (C c gap : ℝ) (i w a b P T m ϱ : ℕ) : Prop where
  i_le : i + 1 ≤ w
  w8 : 8 ≤ w
  Pq : P = (l ^ b) ^ I
  NP : l ^ a = P ^ (δ + 2)
  PT : P = T * w ^ 3
  wT : w ≤ T
  Pm : P = (m * w) ^ 2
  wm : w ≤ m
  ϱ_eq : ϱ = m * w ^ 2 * (l ^ b) ^ ρ * w
  ϱ_dvd : ϱ ∣ P
  c_dvd : l ^ c₀ ∣ P
  gap : Real.log (ϱ / m) ≤ gap * Real.log P
  C_le : C ≤ w
  c_ge : 1 ≤ c * w
  L9 : 9 * Real.log (l ^ a : ℕ) ≤ w
  Le : 2 * Real.log (l ^ a : ℕ) ^ e ≤ w

end HeightLimitLattices.Sc
