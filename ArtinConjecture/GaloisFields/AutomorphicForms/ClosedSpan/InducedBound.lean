import ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
import ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem
open ArtinGaloisProofs.e_adj (qpos one_lt_residueCard₁₈ bd_pos)

section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ae_res {a a' : Dat F} (h : EqAtAlmostAllPlaces a a') : EqAtAlmostAllPlaces (res K a) (res K a') := by
  have h2 := RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_under₆ (F := F) (K := K) h
  filter_upwards [h2] with w hw m hm
  simp only [res]
  exact hw _ (Nat.mul_pos (ArtinGaloisProofs.e_adj.fd_pos (F := F) w) hm)

end two
end ArtinGaloisProofs.e_s3
