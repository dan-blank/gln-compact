import GaussianModel.SteinbergForms.Automorphic.DirichletSeries

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Set LSeries Complex MeasureTheory
open scoped Real

abbrev dyadicHeightMeasure : Measure ℝ := volume.restrict (Ioc 1 2)

instance : IsProbabilityMeasure dyadicHeightMeasure := ⟨by norm_num⟩

def poisson (γ t : ℝ) : ℝ := (1 + (t - γ) ^ 2)⁻¹

@[fun_prop] theorem continuous_poisson (γ) : Continuous (poisson γ) := .fun_inv₀ (by fun_prop) fun _ => by positivity
end SteinbergForms.Analysis
