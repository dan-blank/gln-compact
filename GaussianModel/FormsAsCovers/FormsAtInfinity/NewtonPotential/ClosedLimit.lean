import GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.SeriesConvergence
import GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.FibreAction
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Filter Topology

variable {n : ℕ} {x : Point n} {B : FormOperator n}

attribute [-simp] Fintype.sum_sum_type

def localOps (n : ℕ) : Subalgebra ℂ (FormOperator n) := Algebra.adjoin ℂ
  {B | (∃ h, B = mul h) ∨ (∃ a, B = cliff (wedge a) ∨ B = cliff (contract a)) ∨ ∃ e X, B = wd e X}

lemma ops_le_local : ops n ≤ localOps n := Algebra.adjoin_le fun B b => by
  have m (h) : mul h ∈ localOps n := Algebra.subset_adjoin (.inl ⟨h, rfl⟩)
  cases b with
  | base | beta => exact m _
  | der => exact Algebra.subset_adjoin (.inr (.inr ⟨_, _, rfl⟩))
  | wedge => exact sum_mem fun _ _ => mul_mem (m _) (Algebra.subset_adjoin (.inr (.inl ⟨_, .inl rfl⟩)))
  | contract => exact sum_mem fun _ _ => mul_mem (m _) (Algebra.subset_adjoin (.inr (.inl ⟨_, .inr rfl⟩)))

def closure (W : Forms n) (x : Point n) : ExteriorFockSpace (Idx n) := Z 0 W x + ∑' j, (Z (j + 1) W - Z j W) x

end FormsAsCovers.Infinity.Newton
