import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.NewtonPolytopeWidths
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.Ultraproduct
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.GenericMap
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Families.GoodPlace
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CompactGroups.FewEigenvalues
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CompactGroups.SimpleEigenvalues
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Chebotarev.Parameters
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CompactGroups.ParameterCharacters
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.RankOne
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.DirichletMeans.Rationals
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.SquareOfEigenvalue
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.SatakeOrConjugate
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.SatakeParameters
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Families.UnramifiedForms
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.Descent
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.RankAtLeastThree
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CubicFields.DisjointFieldsByMeans
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.RankTwo
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.TwistBound
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.DirichletMeans.WeilExplicitFormula
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.ConverseTheorem
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Automorphy
import AutomorphicForms.UnramifiedPlaces.GaloisRepresentations.TensorPowerTrick
import AutomorphicForms.UnramifiedPlaces.LocalGroups.LocalMapsConclusions

namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms

theorem leaves : Leaves := ⟨s_width, s_moment, s_limit, s_generic, s_good, fewEigenvalues_holds, s_simple, s_law, s_alg, s_chars s_one, s_dir, hasPositiveUpperDirichletMean_congr, potentialAutomorphy_of_weaklyAutomorphic, s_places, s_empty,
  s_both, s_count s_law, eichlerShimura_satake, s_fam, s_dim, s_down, s_high, s_fields, s_two, s_twists⟩

theorem automorphy (lat : Lattice) (rig : Rigid) (t : AdelicTransferComparison.Transfers) : NoTransfers.AutomorphyOverRat :=
  automorphy_of leaves lat rig conv s_one UnramifiedPlaces.pre (ramanujan' t) t

theorem potential (lat : Lattice) (rig : Rigid) (t : AdelicTransferComparison.Transfers) : Descent.Potential := potential_of_automorphy potentialAutomorphy_of_weaklyAutomorphic (automorphy lat rig t)

end UnramifiedPlaces.PotentialAutomorphy
