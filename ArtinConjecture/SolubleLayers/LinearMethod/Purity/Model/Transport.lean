import Mathlib
import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
import ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
open Blk (Weil weil gal recip H Conj ofChar)
variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K L L₁ : LimitField p} {C I : Type} [NormedField C] [Fintype I] {a : 𝔾 p}

set_option maxHeartbeats 60000
namespace Tr

theorem locDeg_conj {L L₁ : Subgroup (𝔾 p)} (h : ∀ g, a * g * a⁻¹ ∈ L ↔ g ∈ L₁) (w : Place p) : (a • w).locDeg L = w.locDeg L₁ := by
  have e : L.comap (MulAut.conj a).toMonoidHom = L₁ := Subgroup.ext h
  rw [Place.locDeg, Place.locDeg, ← e, Subgroup.relIndex_comap]
  congr 1; ext g
  rw [Subgroup.mem_map_equiv, Place.mem_D_smul]; rfl

end Tr



variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

end ArtinSoluble.L.Purity₂.Mod
