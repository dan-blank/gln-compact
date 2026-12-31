import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.Defs
import AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings
import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.GroupData
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.ConjugatePlaces

namespace PadicSections
namespace G

open Classical B ProSigmaTower SigmaPlaceStabilizerConj FunctionFieldLFunctionRoots

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

variable (k L A) in
abbrev primeToPTower (p : ℕ) : IntermediateField L A := sgT k L A {r | r.Prime ∧ r ≠ p} Set.univ

variable (k L A) in
abbrev primeToPGaloisGroup (p : ℕ) : Type := sigmaGaloisGroup k L A {r | r.Prime ∧ r ≠ p} Set.univ

variable (k L A) in
abbrev primeToPTowerPlaces (p : ℕ) : Type := sigmaTowerPlace k L A {r | r.Prime ∧ r ≠ p} Set.univ

def fixedSubfieldOfSet {T : Type} [Field T] (S : Set (T ≃+* T)) : Subfield T where
  carrier := {t | ∀ s ∈ S, s t = t}
  mul_mem' := fun {a b} ha hb s hs => by rw [map_mul, ha s hs, hb s hs]
  one_mem' := fun s _ => map_one s
  add_mem' := fun {a b} ha hb s hs => by rw [map_add, ha s hs, hb s hs]
  zero_mem' := fun s _ => map_zero s
  neg_mem' := fun {a} ha s hs => by rw [map_neg, ha s hs]
  inv_mem' := fun a ha s hs => by rw [map_inv₀, ha s hs]

def towerAutOfSubgroup {p : ℕ} (ps : primeToPTower k L A p ≃+* primeToPTower k L A p)
    [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)] (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (H : Subgroup V.FrobeniusSemidirectProduct) : Set (primeToPTower k L A p ≃+* primeToPTower k L A p) :=
  {r | ∃ h ∈ H, ∀ t, r t = h.left (((ps : RingAut (primeToPTower k L A p)) ^ Multiplicative.toAdd h.right) t)}

def levelFixedField₂ {p : ℕ} (ps : primeToPTower k L A p ≃+* primeToPTower k L A p)
    [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)] (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (N : Subgroup (primeToPGaloisGroup k L A p)) (j : ℕ) : Subfield (primeToPTower k L A p) :=
  fixedSubfieldOfSet (towerAutOfSubgroup ps V (V.levelSubgroup₃ N j))

end G
end PadicSections
