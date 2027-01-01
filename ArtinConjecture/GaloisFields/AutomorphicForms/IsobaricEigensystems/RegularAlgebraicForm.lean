import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
import Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.StandardParabolics
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SphericalAction
import Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.FormAndRepresentation
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ModelOverSubfield
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.ClozelConjugation
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Topology Classical
open NumberField IsDedekindDomain Filter AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology (cohomologyBottomDegree)
noncomputable section
namespace ArtinGaloisProofs.l1c
variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

theorem sqrt_pow (v : Pl E) (d : ℕ) : (SymplecticTransfer.qv v : ℂ) ^ ((d : ℂ) / 2) = (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ d := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ v).le, ← Complex.cpow_nat_mul]
  congr 1
  push_cast
  ring

theorem ev_eq (v : Pl E) (n j : ℕ) (s : Multiset ℂ) :
    UnitaryTraceFormula.ev v n j s = (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ (j * (n - j)) * s.esymm j := by
  rw [UnitaryTraceFormula.ev, sqrt_pow]

theorem unit_sat (π : AutomorphicTensorProduct.CF E) : ∃ u : AutomorphicTensorProduct.CF E, ∃ x : ℝ, u.f.Unitary ∧ ∀ᶠ v in cofinite, (u.f.loc v).Sph ∧
    AutomorphicTensorProduct.sat (π.f.loc v) = (AutomorphicTensorProduct.sat (u.f.loc v)).map (fun a : ℂ => a * (((SymplecticTransfer.qv v) ^ (-x) : ℝ) : ℂ)) := by
  obtain ⟨x, u, hu, e⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs π.f π.2
  refine ⟨AutomorphicTensorProduct.cf u π.2, x, hu, ?_⟩
  filter_upwards [BaseChangeAndInduction.ae_sph BaseChangeAndInduction.Main.glob ({AutomorphicTensorProduct.cf u π.2, π} : AutomorphicTensorProduct.Isob E)] with v hv
  have s : (u.loc v).Sph := hv (AutomorphicTensorProduct.cf u π.2) (by simp)
  have s' : ((u.twAbs x).loc v).Sph := e ▸ hv π (by simp)
  refine ⟨s, ?_⟩
  rw [e, AutomorphicTensorProduct.sat_twAbs CyclicBaseChange.Top.inn π.2 x s s']
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ v).le, Complex.ofReal_neg]
  exact mul_comm _ _

end ArtinGaloisProofs.l1c
