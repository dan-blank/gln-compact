import ArtinConjecture.GaloisFields.Statements.MatrixSchwartzFunctions.EquivariantMap
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
set_option autoImplicit false
open Matrix WithZero IsDedekindDomain
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.CongruenceBoxRanks
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem exists_unif (x : LocalCorrespondence.LF) : ∃ ϖ : x.Kˣ, RamanujanSelberg.Unif x.v ϖ := by
  obtain ⟨a, ha⟩ := x.v.valuedAdicCompletion_surjective x.F (exp (-1 : ℤ))
  have h0 : a ≠ 0 := by
    intro h; rw [h, map_zero] at ha; exact exp_ne_zero ha.symm
  exact ⟨Units.mk0 a h0, ha⟩
end ArtinGaloisProofs.CongruenceBoxRanks
