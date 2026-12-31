import ArtinConjecture.SolubleLayers.AutomorphicForms.SimplicialFans.ConvexHull
import ArtinConjecture.SolubleLayers.AutomorphicForms.SimplicialFans.Scaling
import ArtinConjecture.GaloisFields.Topology.FanSubdivision.BarycentricSubdivision
import ArtinConjecture.GaloisFields.Topology.FanSubdivision.Refinement
import ArtinConjecture.GaloisFields.Topology.InvariantFans.RayReductionStatements
import ArtinConjecture.GaloisFields.Topology.FanSubdivision.FanExistence
namespace ArtinSoluble.X.SimplicialFan
open ArtinGalois.TFan

theorem FanExP_holds : ArtinGalois.TFan.FanExP := fun E _ _ _ Ω G _ _ 𝒱 o pr adm => fan_of_unimodular o pr adm fun a pr adm det => by
  obtain ⟨S, H, inv⟩ := exists_net o pr det
  obtain ⟨F, f, i, -⟩ := barySub_holds E Ω G a _ o pr (H.polyhedralFan_boundedFaces o) (faces_invariant inv)
  obtain ⟨F', f', i', s, -⟩ := refine_holds E Ω G a F 𝒱 o pr f i adm
  exact ⟨F', f', i', s⟩

end ArtinSoluble.X.SimplicialFan
