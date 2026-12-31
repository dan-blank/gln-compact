import GaussianModel.SteinbergRankThree.Automorphic.Defs
import GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.Main
import GaussianModel.RankTwo.Automorphic.Covers.Curve.SymmetricPowers
import GaussianModel.RankTwo.Automorphic.Ideals.BoundaryResidues

noncomputable section

namespace SteinbergRankThree.Analysis.Covers

open NumberField Filter Topology Finset MeasureTheory Automorphic Automorphic.Local GaussianFoundations.HeckeCharacters₂
open ArithmeticFunction (vonMangoldt)

variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {f : G → ℂ} {s : ℂ}

open scoped Classical

variable (S : Finset (Place F)) {b c : Power F → ℂ} {σ η : ℝ}

def part (b : Power F → ℂ) (s : ℂ) : ℂ := ∑' x : Power F, (if x.1 ∈ S then b x else 0) / (x.2 : ℕ) / (size x : ℂ) ^ s

def major (σ : ℝ) (x : Power F) : ℝ := (if x.1 ∈ S then 1 else 0) / (size x : ℝ) ^ σ

theorem summable_major (p : 0 < σ) : Summable (major S σ) := by
  refine (summable_prod_of_nonneg fun x => by unfold major; positivity).2 ⟨fun v => .mul_left (if v ∈ S then 1 else 0) ?_,
    summable_of_ne_finset_zero (s := S) (by simp +contextual [major])⟩
  refine ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (Nat.one_lt_cast.2 (one_lt_pnorm v)) p))).comp_injective
    PNat.coe_injective).congr fun k => ?_
  simp [size, Real.rpow_pow_comm]

variable {S}

variable (S)

end SteinbergRankThree.Analysis.Covers
