import GaussianModel.Foundations.Moduli.Matrices.Tables
import GaussianModel.Foundations.Classes.Main

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Set

structure Geometry (F : Type) [Field F] (α : Type) [Lattice α] [OrderBot α] [RankLattice α] where
  (u r : ℝ)
  X : F × F → ℝ → α
  D : Fˣ × F → ℝ → α
  pos : 0 < u
  anti_X (x) : Antitone (X x)
  anti_D (l) : Antitone (D l)
  top (x l) : X x 0 = D l 0
  on (j) {a c} : a ∈ Icc 0 1 → c ∈ Icc 0 1 → rk (X (point 0 j) a ⊓ D j.1 c) = r + u * ((1 - c) ^ 2 - (max a c - c) ^ 2)
  off (j c) {d} : d ≠ 0 → rk (X (point d j) (1 - c) ⊓ D j.1 c) = r

end GaussianFoundations.Moduli.Matrices
