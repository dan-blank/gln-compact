import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.ParameterAndWeight
import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import AutomorphicForms.GeneralLinear.NumberFields.Parts.Glue
import GaussianModel.FiniteCovers.Assembly.Purity.WeilNumbers
import GaussianModel.FiniteCovers.Assembly.Purity.Companions
import AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.BoundedMatrixCoefficient
import AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.ConditionalTheorems
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Steps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.EigenformParameters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RepresentedSums
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries

variable [GeneralLinearForms.UnderRamanujan.RamH]

section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace GeneralLinearForms.Link.A.Coef
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_endI GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound GeneralLinearForms.Main.Top
theorem temperedAE_of_eigen_under_ramanujan {k : Type} [Field k] [NumberField k] (f : Form k) (h : Eigen f) : f.IsTemperedAtAlmostAllPlaces := UnderRamanujan.fl k f.n f rfl h
theorem flat_s (k : Type) [Field k] [NumberField k] (m : ℕ) : HasIwahoriTypePlaces k m := fun T => by
  obtain ⟨u, hu, ϖ, ξ, -, h, -⟩ := s_TemperedEverywhere_St_xi k m T
  exact ⟨u, hu, _, ξ, h, fun f _ ⟨_, h, _⟩ _ => temperedAE_of_eigen_under_ramanujan f (h.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩)⟩
end GeneralLinearForms.Link.A.Coef
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.Proofs₂.TemperedWhittakerRestriction GeneralLinearForms.Main.Top Coef
theorem s_one_s : St_one := by
  intro k _ _ _ P τ m φ hφ Ξ hP hτ hT hE hΞ
  have kil := globalArchimedeanVectors_kil_holds
  obtain ⟨ν, hν⟩ := (haar_measure_and_test_functions_exist ℂ (m + 1)).1
  obtain ⟨l, h1, h2⟩ := hi kil P hP hτ hT ⟨m + 1, m.succ_pos, φ, hφ⟩ ν hν (temperedAE_of_eigen_under_ramanujan _ hE)
  obtain ⟨r, hr⟩ := s_ArchimedeanBounds_convolutionImprovesBounds ℂ m ν l hν h1 fun h => by
    obtain ⟨ν', hν'⟩ := (haar_measure_and_test_functions_exist ℂ m).1
    obtain ⟨W, w1, w2, w3⟩ := exists_whittakerType_apply_one_ne_zero s_converseTheoremPreliminaries_St_base s_Rw_St_co4 hφ
    obtain ⟨lam, q1, q2⟩ := s_PoincareParseval_St_low0 k ℂ P m h ν' W hP hν' (flat_s k m) (fun φ' h' e => hi kil P hP hτ hT _ ν' hν' e) w1 w2 w3
    exact ⟨lam, q1, s_ArchimedeanBounds_St_low ℂ m ν' lam hν' q1 q2⟩
  exact coef k ℂ P m ν φ hφ l r Ξ hΞ hP hν hE h2 hr
end GeneralLinearForms.Link.A
end
end

namespace GeneralLinearForms.Link
open A
theorem allowedExponents_of_halfIntegral : A.Alw := s_allowed (cowling_haagerup_howe_bound s_space s_theta s_one_s (s_dense s_space)) s_smooth s_place s_cls s_ker s_pair
end GeneralLinearForms.Link
