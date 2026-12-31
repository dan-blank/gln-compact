import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicSubgroups
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F.RationalPolarisationFq
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.A

lemma exists_place_valuationRing_eq_of_eq {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (b : Qb) (hb : b = a) : ∃ p' : MoretBaillyTheory.PlaceOverPoint₂ b, p'.O = p.O := by
  subst hb
  exact ⟨p, rfl⟩

end DworkFamily.F.RationalPolarisationFq
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F.RationalPolarisationFq
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.A

section
variable {L : Fld} (S : Sg (kp L)) {Q : Type} [Group Q] (Ad B : FunctionFieldGaloisGroup (kp L) →* Q)

lemma st_pow {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {F : Fld} {x : FunctionFieldGaloisGroup F} (h : MemPlaceDecompositionGroup pl x) (j : ℕ) : MemPlaceDecompositionGroup pl (x ^ j) := by
  induction j with
  | zero => exact fun z => Iff.rfl
  | succ j ih => rw [pow_succ]; exact J.MemPlaceDecompositionGroup₂.mul ih h

end
end DworkFamily.F.RationalPolarisationFq
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.RationalPolarisationFq
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr

lemma nat_smul_mem {P : Ideal Zb} {s : G} {l : ℕ} (h : (l : Zb) ∈ s • P) : (l : Zb) ∈ P := by
  have h1 := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 h
  have e : s⁻¹ • (l : Zb) = (l : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) l
  rwa [e] at h1

end DworkFamily.F.RationalPolarisationFq
end
end
