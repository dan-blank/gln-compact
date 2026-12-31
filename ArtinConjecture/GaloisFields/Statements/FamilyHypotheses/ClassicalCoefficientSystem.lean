import ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.FiniteModelCases
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
section defs
variable {B : Base} (D : Datum B)
abbrev HUc {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M)
    (i : ℕ) : Type := (LevelCochainComplex₃ D U ρ).homology i
abbrev cohomologyEndOfEnd {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M}
    (ψ : FuR D U ρ ⟶ FuR D U ρ) (i : ℕ) : Module.End R (HUc D U ρ i) :=
  (HomologicalComplex.homologyMap (cochainMapOfHom D ψ) i).hom
abbrev repCc (c : Coef B) (cc : ℕ) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) :=
  twistedWeightModuleRep D c Lt (Ql B.p) 0 cc ε
abbrev algebraicCoeffRepPadic (c : Coef B) (U' : Subgroup (FiniteAdelicGL₁₁ D)) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) :
    Representation (Ql B.p) U' (TensorProduct c.O (Ql B.p) Lt) :=
  twRep Lt (Ql B.p) (fun u : U' => pPart D u.1) (fun _ => 1)
end defs

end ArtinGalois.Fam
