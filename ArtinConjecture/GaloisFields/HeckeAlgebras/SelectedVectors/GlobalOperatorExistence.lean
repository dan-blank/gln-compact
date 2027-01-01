import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.DeRhamHypotheses
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalHeckeOperator
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.CuspidalOccurrence

variable {B : Base} (D : Datum B)

theorem orbit_finite_loc {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] (K : Subgroup G)
    (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (t : G) :
    (MulAction.orbit K (t : G ⧸ K)).Finite := by
  have : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology ho
  have h : IsCompact ((fun k : G => ((k * t : G) : G ⧸ K)) '' (K : Set G)) :=
    hc.image (continuous_quotient_mk'.comp (continuous_mul_const t))
  refine h.finite_of_discrete.subset ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k, k.2, rfl⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)} (s : Finset (FiniteAdelicGL₁₁ D ⧸ U))

end ArtinGaloisProofs.GlobalHeckeOperator
