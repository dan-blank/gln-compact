import ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroComparison
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
section f0defs
variable {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (cc : ℕ)

def invNebentypusAtWeightPoint (u : FiniteAdelicGL₁₁ D) : (Ql B.p)ˣ :=
  Units.map f.toMonoidHom
    (Units.map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).toMonoidHom ((ArtinSoluble.Iwasawa.of (A := c.O)).toHomUnits (normDetCharacter D u)⁻¹) *
      (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c n) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))) (logLowerBlockDet D n u)⁻¹)
def twistedLevelRepAtPoint : Representation (Ql B.p) (LevelSubgroup D n cc) (LatticeScalarExtension W0 (c := c)) :=
  twRep (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtWeightPoint f u.1)
def monoidActionAtWeightPoint (x : FiniteAdelicGL₁₁ D) : LatticeScalarExtension W0 (c := c) →ₗ[Ql B.p] LatticeScalarExtension W0 (c := c) :=
  f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D x)⁻¹) * LevelWeightDiamondAlgebra.of D c (logUnitPartLeviLowerBlockDet D n x)⁻¹) •
    scAct D (DescendedBasicLattice c W0) (Ql B.p) 1 (pPart D x)
abbrev TwistedCohomologyAtPoint (i : ℕ) : Type := (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc)).homology i
structure OperatorChoiceAtLevel (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) where
  T : PlaceOutsideLevel D n → Fin D.N → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc))
  U : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc))
  P : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc))
  M : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc))
  hT : ∀ w i, IsTop D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w.1 (i.val + 1) (T w i)
  hU : ∀ w, IsUpOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w.1 (πU w) (zF W0 w.1 (πU w)) (U w)
  hP : ∀ w i, i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w.1 i (monoidActionAtWeightPoint W0 f) (P w i)
  hM : ∀ w i, i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w.1 i (monoidActionAtWeightPoint W0 f) (M w i)

variable {W0 f cc}
abbrev twistedCohomologyEnd (i : ℕ) (m : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc)) :
    Module.End (Ql B.p) (TwistedCohomologyAtPoint W0 f cc i) := (HomologicalComplex.homologyMap m i).hom
variable {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}
def InvertibleOperatorFamilyAtLevel (o : OperatorChoiceAtLevel W0 f cc πU) (i : ℕ) : InvertibleOperatorIndex D n → Module.End (Ql B.p) (TwistedCohomologyAtPoint W0 f cc i)
  | Sum.inl w => twistedCohomologyEnd i (cochainMapOfHom D (o.U w))
  | Sum.inr w => twistedCohomologyEnd i (cochainMapOfHom D (o.P w (B.b + 1)))
def TopNilpotentOperatorFamily (o : OperatorChoiceAtLevel W0 f cc πU) (i : ℕ) : NilpotentOperatorIndex D n → Module.End (Ql B.p) (TwistedCohomologyAtPoint W0 f cc i)
  | Sum.inl (w, j) => ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • twistedCohomologyEnd i (cochainMapOfHom D (o.P w j.val)) -
        ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1
  | Sum.inr (w, j) => ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • twistedCohomologyEnd i (cochainMapOfHom D (o.M w j.val)) -
        (Nat.choose B.b j.val : Ql B.p) • twistedCohomologyEnd i (cochainMapOfHom D (o.P w (B.b + 1)))
end f0defs
end ArtinGalois.Fam
