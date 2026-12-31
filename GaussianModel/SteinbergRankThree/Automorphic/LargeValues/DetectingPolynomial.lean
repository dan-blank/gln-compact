import GaussianModel.SteinbergRankThree.Automorphic.LargeValues.PrimeSumDomination
import GaussianModel.SteinbergRankThree.Automorphic.PrimeMeans
import GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic
import GaussianModel.RankTwo.Automorphic.AdjointSquare.AnalyticConductor

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open NumberField Filter Finset Real Sieve ComplexConjugate
open Automorphic (pnorm_pos one_le_absNorm isCoprime_place absNorm_le_of_dvd)
open Automorphic.Adjoint (archSize_add le_sizeAt sizeAt_le)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {A : Series S} {C q : ℝ} {g s : Ideal (𝓞 F) → ℂ} {𝔡 𝔵 : Ideal (𝓞 F)}

theorem ideals_one : ideals F 1 = {⊤} := by
  ext 𝔫
  by_cases h : 𝔫 = ⊥ <;> simp [mem_ideals, Nat.le_one_iff_eq_zero_or_eq_one, Ideal.absNorm_eq_zero_iff, h]

@[simp] theorem poly_one (ψ : Hecke F) (t) : poly 1 1 ψ t = 1 := by simpa [poly, ideals_one] using ψ.χ.map_one

@[simp] theorem mass_one : mass (F := F) 1 1 = 1 := by simp [mass, ideals_one]

end SteinbergRankThree.Analysis.Detect
