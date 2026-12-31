import ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem sol_map_map {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (P : Sol F n R) (f : R →+* R')
    (g : R' →+* R'') : (P.map f).map g = P.map (g.comp f) := by
  cases P
  simp only [Sol.map, Matrix.map_map]
  rfl

theorem cmpMap_map {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (c : Cmp F n R) (f : R →+* R')
    (g : R' →+* R'') (v g') : ((cmpMap f c) v g').map g = (c v g').map (g.comp f) := by
  simp [cmpMap, Matrix.map_map]

theorem isLocalHom_algebraMap (L : Dom E) (c : Cmp F n L) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)] :
    IsLocalHom (algebraMap L (U c S)) := by
  have e : algebraMap L (U c S) = (Ideal.Quotient.mk (solIdeal c S)).comp (algebraMap L (Ser L (SolutionCoordinate F n))) := rfl
  have : IsLocalHom (Ideal.Quotient.mk (solIdeal c S)) :=
    Function.Surjective.isLocalHom (Ideal.Quotient.mk (solIdeal c S)) Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap L (Ser L (SolutionCoordinate F n))) := AnalyticLocalRing.loc
  rw [e]; infer_instance

end ArtinAllFieldsProofs.EventuallyVersal
