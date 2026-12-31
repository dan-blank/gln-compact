import ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Stalk
import ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Fibre
noncomputable section
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open ArtinSoluble ArtinSoluble.CA IsLocalRing CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {A R K G U : Type} [CommRing A] [CommRing R] [IsCNL R] [Field K] [CommGroup G] [CommGroup U] {I J : Ideal R}

theorem regular_etale {C : Type} [CommRing C] [IsRegularLocalRing A] [FFinite p A] [IsLocalRing C] [IsNoetherianRing C] [FFinite p C] {f : A →+* C} (h : PEtale p f)
    (m : (p : C) ∈ maximalIdeal C) : IsRegularLocalRing C := by
  have : IsRegularRing A := by apply ArtinAllFields.RegularLocalRings.isRegularRing
  have := ((ArtinAllFields.Stalk.etale_local h _ (maximalIdeal C) rfl).regular_iff (by
    simpa only [map_natCast] using (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (maximalIdeal C)) (maximalIdeal C) _).2 m)).2 inferInstance
  exact .of_ringEquiv (IsLocalization.atUnits C (maximalIdeal C).primeCompl (S := Localization.AtPrime (maximalIdeal C)) fun _ => not_not.1).symm.toRingEquiv

theorem regular_map [FFinite p A] [FFinite p R] [PComplete p R] {f : A →+* R} (et : PEtale p f) {I : Ideal A} (h : IsRegularLocalRing (A ⧸ I)) (ne : I.map f ≠ ⊤) :
    IsRegularLocalRing (R ⧸ I.map f) := by
  have := LocalRingTheory.loc_quot ne
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I.map f))
  exact regular_etale (et.quotient I) (map_nonunit (Ideal.Quotient.mk _) _ (PComplete.mem_maximalIdeal p R))

end ArtinAllFields.GaloisLifts.LinkedCharacters
