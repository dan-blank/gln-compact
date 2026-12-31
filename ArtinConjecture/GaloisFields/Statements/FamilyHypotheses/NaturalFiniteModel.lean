import ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroFiniteModel
import ArtinConjecture.GaloisFields.Statements.FiniteModel.UniformLevel
import ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.GluingPart02
import ArtinConjecture.GaloisFields.Families.LimitComparison.Gluing
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
section defs
variable {B : Base} {D : Datum B} {c : Coef B}

abbrev comapOpenIdeal (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (I : ℕ → Ideal f0.range) (m : ℕ) : Ideal (LevelWeightDiamondAlgebra D c 0) :=
  (I m).comap f0.rangeRestrict

def quotComapOpenIdealEquiv (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (I : ℕ → Ideal f0.range) (m : ℕ) : LevelWeightDiamondAlgebra D c 0 ⧸ comapOpenIdeal f0 I m ≃+* f0.range ⧸ I m :=
  RingEquiv.ofBijective (Ideal.quotientMap (I m) f0.rangeRestrict le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective (RingHom.rangeRestrict_surjective _)⟩

def rangeToQuotComapOpenIdeal (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (I : ℕ → Ideal f0.range) (m : ℕ) : f0.range →+* LevelWeightDiamondAlgebra D c 0 ⧸ comapOpenIdeal f0 I m :=
  (quotComapOpenIdealEquiv f0 I m).symm.toRingHom.comp (Ideal.Quotient.mk (I m))


end defs

set_option maxHeartbeats 800000 in
def LevelZeroModelMatching : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ m, MatchT W0 C πU 0 (comapOpenIdeal f0 I m) cc

set_option maxHeartbeats 800000 in
def LevelZeroModelMatchingFinOrder : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    IsOfFinOrder χ.μ → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ m, MatchT W0 C πU 0 (comapOpenIdeal f0 I m) cc


end ArtinGalois.Fam
