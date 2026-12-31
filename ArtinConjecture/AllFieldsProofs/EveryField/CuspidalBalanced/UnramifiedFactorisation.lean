import ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B
open ArtinAllFields ArtinAllFields.EF.Sh IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {n : ℕ}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem isPrimeSet_pPlaces (K : ArtinSoluble.LimitField p) : ArtinSoluble.IsPrimeSet K.toSubgroup (ArtinSoluble.pPlaces p) where
  stable := fun g _ w hw => by
    show (g • w).char = _
    rw [ArtinSoluble.Place.char_smul]
    exact hw
  finite := (Set.finite_singleton (Filter.Germ.const p)).subset fun _ ⟨w, hw, e⟩ => e ▸ hw

def congr (r : ArtinSoluble.MatRep F.G (Fin n) O) (m : ℕ) : Subgroup F.G :=
  MonoidHom.ker (((Ideal.Quotient.mk (maximalIdeal O ^ m)).mapMatrix : Matrix (Fin n) (Fin n) O →+* _).toMonoidHom.comp r)

end ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B
