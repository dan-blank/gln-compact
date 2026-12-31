import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.Roots
import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.OrthogonalEigenvalues
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Defs
import GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions

namespace SteinbergRankThree.Full.Cases

open ComplexConjugate Filter Finset Maass.Legs Automorphic.Tower SteinbergRankThree.Full.Statement
open Analysis (Place pnorm IsChar IsUnitary)
open Automorphic (ind isChar_one)

variable {K G : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Group G] [TopologicalSpace G] {d : ℕ}

open Classical in
noncomputable def extend {H : Subgroup G} (f : H → ℂ) (g : G) : ℂ := if h : g ∈ H then f ⟨g, h⟩ else 0

omit [TopologicalSpace G] in
theorem ind_eq {H : Subgroup G} [Fintype (G ⧸ H)] {f : H → ℂ} (g) : ind f g = ∑ c : G ⧸ H, extend f (c.out⁻¹ * g * c.out) := finsum_eq_sum_of_fintype _

variable {frob : ℕ → G} {H : Subgroup G} {Fr : Place K → H} {f ω : H → ℂ} (h : Above frob H Fr) (three : Module.finrank ℚ K = 3)
  (sum : ∀ᶠ p : Nat.Primes in cofinite, ∑ v ∈ primesAbove K p, Real.logb p (pnorm v) = Module.finrank ℚ K)
include h three sum

variable [IsTopologicalGroup G] {α : ℕ → Multiset ℂ} {β : Place K → Fin 3 → ℂ}

end SteinbergRankThree.Full.Cases
