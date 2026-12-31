import ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Minimal
import ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Construction
import ArtinConjecture.AllFields.GaloisPoints.Representability
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module Iwasawa TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

omit [Fact p.Prime] in
theorem dual_complete {R : Type} [CommRing R] [IsCNL R] :
    IsAdicComplete ((maximalIdeal R).comap (TrivSqZeroExt.fstHom R R R).toRingHom) (DualNumber R) := by
  have fin : (algebraMap R (DualNumber R)).Finite := RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite R (R × R)))
  have : Module.Finite R (DualNumber R) := RingHom.finite_algebraMap.1 fin
  have : IsNoetherianRing (DualNumber R) := IsNoetherianRing.of_finite R _
  refine complete_of_le (complete_of_finite (IsCNL.isAdicComplete (R := R)) fin) (IsNoetherian.noetherian _) fun a ha => ?_
  have ha : a.fst ∈ maximalIdeal R := ha
  refine ⟨2, ?_⟩
  have : a ^ 2 = algebraMap R (DualNumber R) a.fst * (algebraMap R (DualNumber R) a.fst + (inr a.snd + inr a.snd)) := by
    rw [TrivSqZeroExt.algebraMap_eq_inl]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [sq,]
    · simp [sq,]; ring
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

end ArtinAllFieldsProofs.YSeeds
