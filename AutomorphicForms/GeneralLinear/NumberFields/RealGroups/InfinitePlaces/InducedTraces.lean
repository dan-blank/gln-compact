import AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Induction
import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import AutomorphicForms.GeneralLinear.Assembly.Theorems.RationalField
import AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.DegreeOnePlaces
import AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters
import AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSums
import AutomorphicForms.GeneralLinear.Assembly.Towers.InducedMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.DistinctTwists
import AutomorphicForms.GeneralLinear.Assembly.Towers.Averaging
import AutomorphicForms.GeneralLinear.Assembly.Towers.FundamentalUnits
import AutomorphicForms.GeneralLinear.Assembly.Towers.Family
import AutomorphicForms.GeneralLinear.Assembly.Towers.PowerSums
import AutomorphicForms.GeneralLinear.Assembly.Towers.GaloisConjugates
import AutomorphicForms.GeneralLinear.Assembly.Towers.Matching
import AutomorphicForms.GeneralLinear.Assembly.Towers.Decomposition
import AutomorphicForms.GeneralLinear.Assembly.Towers.Adjoint
import AutomorphicForms.GeneralLinear.Assembly.Towers.AbelMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.SplitPlaces
import AutomorphicForms.GeneralLinear.Assembly.Towers.RationalRepresentations
import AutomorphicForms.GeneralLinear.Assembly.Towers.RootProducts
import AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms
import AutomorphicForms.GeneralLinear.Assembly.Towers.GaussianField
import AutomorphicForms.GeneralLinear.Assembly.Towers.Conclusion
import AutomorphicForms.GeneralLinear.Assembly.Towers.WeakTransfers

open NumberField Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Main.Top
namespace Ind
variable {k : Type} [Field k] [NumberField k]

theorem was : Was := cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr

theorem sum_of_weaklyAutomorphic {a : Sys k} (h : IsWeaklyAutomorphic a) : R.Sum a := by
  obtain ⟨S, l, hl, e⟩ := h
  refine ⟨l, fun c hc => ?_, S.eventually_cofinite_notMem.mono e⟩
  obtain ⟨f, hf⟩ := (hl c hc).1
  obtain ⟨E, hE⟩ := (s_eig k).1 f S c hf
  exact ⟨f.n, f.pos, toReleaseK E, S.eventually_cofinite_notMem.mono fun v hv => (hE v hv).symm⟩

end Ind

end GeneralLinearForms.Link.A
