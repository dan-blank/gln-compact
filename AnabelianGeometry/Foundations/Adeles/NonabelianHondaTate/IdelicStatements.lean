import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.Defs

namespace PadicSections
namespace G

open Classical

variable {F Om Pl : Type} {R : Pl → Type} [Field F] [Fintype F] [Field Om]
  [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]

noncomputable def reducedDivisorOfFinset (T : Finset Pl) : Pl →₀ ℤ := ∑ y ∈ T, Finsupp.single y 1

noncomputable def canonicalDegreeAtLevel (A : IdeleCharacterData F Om Pl R) (T : Finset Pl) : ℤ :=
  2 * (A.g : ℤ) - 2 + residueDivisorDegree (F := F) (R := R) (reducedDivisorOfFinset T)

noncomputable def charAtDivisor (ch : DivisorUnitIdele Pl R →* Omˣ) (E : Pl →₀ ℤ) : Om :=
  ((ch (Multiplicative.ofAdd E, 1) : Omˣ) : Om)

def IsCanonicalIdele (A : IdeleCharacterData F Om Pl R) (T : Finset Pl) (om : DivisorUnitIdele Pl R) : Prop :=
  residueDivisorDegree (F := F) (R := R) (Multiplicative.toAdd om.1) = canonicalDegreeAtLevel A T ∧
  ∀ ch ∈ A.CC, ¬ IsTrivialInDegreeZero (F := F) ch → ∀ T' ⊆ T, IsIdeleCharConductor ch T' →
    (constantFieldCard (F := F) : Om) * effectiveDivisorCharSum₂ (F := F) ch T' (canonicalDegreeAtLevel A T') * charAtDivisor ch (reducedDivisorOfFinset (T \ T'))
      = (constantFieldCard (F := F) : Om) ^ A.g * ((ch om : Omˣ) : Om) * localGaussSumProduct A.ps ch T'

noncomputable def ideleValue (x : DivisorUnitIdele Pl R) (y : Pl) : R y :=
  if Multiplicative.toAdd x.1 y = 0 then (x.2 y : R y) else 0

noncomputable def sectionValueCount (A : IdeleCharacterData F Om Pl R) (T : Finset Pl) (b : DivisorUnitIdele Pl R)
    (v : (y : T) → R y) : ℕ :=
  Nat.card {u : DivisorUnitIdele Pl R // u ∈ commonCharKernel A ∧ 0 ≤ Multiplicative.toAdd (u * b).1 ∧
      ∀ y : T, ideleValue (u * b) y = v y} + if v = 0 then A.ka else 0

def PoissonSummation : Prop :=
  ∀ (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om] [IsAlgClosed Om]
    [CharZero Om] [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]
    (A : IdeleCharacterData F Om Pl R), IsAdmissibleCharData A → ∀ T : Finset Pl, T.Nonempty → ∀ om, IsCanonicalIdele A T om →
    ∀ (b : DivisorUnitIdele Pl R) (x : (y : T) → R y),
      (constantFieldCard (F := F) : ℚ) * (∑ v ∈ Finset.univ.filter
          (fun v : (y : T) → R y => ∑ y : T, Algebra.trace F (R y) (v y * x y) = 0),
          (sectionValueCount A T b v : ℚ)) - ∑ v, (sectionValueCount A T b v : ℚ)
        = ((constantFieldCard (F := F) : ℚ) - 1) *
          (constantFieldCard (F := F) : ℚ) ^ (residueDivisorDegree (F := F) (R := R) (Multiplicative.toAdd b.1) + 1 - A.g)
          * (sectionValueCount A T (om * b⁻¹) x : ℚ)

end G
end PadicSections
