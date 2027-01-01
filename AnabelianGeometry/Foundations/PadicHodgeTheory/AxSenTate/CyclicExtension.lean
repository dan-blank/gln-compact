import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelBijection
import AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs
import AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.QuotientAction
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.UnramifiedRestriction
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FiniteAutomorphismOrder
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ThreePointRigidity
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
noncomputable section
open Classical
namespace PadicSections.G.PrimeDegreeCyclicExtension
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem fixIn (hAx : AxLemma₄) (K : FinitePadicSubfield l) {x : ℂ_[l]} (h : ∀ σ, IsIsometryFixingField K σ → σ x = x) : x ∈ K.1 := by
  obtain ⟨c, hc⟩ := hAx l
  have := K.2
  have hcl : IsClosed (K.1 : Set ℂ_[l]) := by
    have := Submodule.closed_of_finiteDimensional (K.1.toSubalgebra.toSubmodule)
    simpa using this
  suffices hm : x ∈ closure (K.1 : Set ℂ_[l]) by rw [hcl.closure_eq] at hm; exact hm
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hΔ : 0 < ε / (|c| + 1) := by positivity
  obtain ⟨y, hy, hxy⟩ := hc K.1 (Algebra.IsAlgebraic.of_finite _ _) x _ hΔ
    (fun σ hσ hfix => by rw [h σ ⟨hσ, hfix⟩, sub_self, norm_zero]; exact hΔ.le)
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  have h1 : c * (ε / (|c| + 1)) ≤ |c| * (ε / (|c| + 1)) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hΔ.le
  have h2 : |c| * (ε / (|c| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg c]
  linarith

end PadicSections.G.PrimeDegreeCyclicExtension
