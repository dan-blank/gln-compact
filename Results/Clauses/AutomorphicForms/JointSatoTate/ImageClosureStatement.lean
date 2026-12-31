import Results.Clauses.AutomorphicForms.JointSatoTate.Statement

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter FontaineMazurTheory.Elliptic
open FontaineMazurTheory.SatoTate (HasNaturalMean)
open GeneralLinearForms.MainStatements₂.Classical2 (Normal nm)
open GeneralLinearForms.MainStatements₂.Sato2 (Moment Apart IsDihedral)

namespace MainClauses.ArithmeticGeometry.Joint
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI SphI)
open Lift (U)

variable (D : Datum) (k : Fld) [NumberField k]

def FrobeniusClasses : Prop := ∀ (J : Type) [Fintype J] (n : J → ℕ) (A : J → Isob k) (ρ : ∀ i, Rep D k (n i)) (v z z'), (∀ i, IsParameter (A i) (ρ i) ∧ SphI (A i) v) →
  IsFrobenius v z → IsFrobenius v z' → IsConj (toImage (family ρ) z) (toImage (family ρ) z')

def Example : Prop := ∃ (N N' : ℕ) (χ : DirichletCharacter ℂ N) (χ' : DirichletCharacter ℂ N'), ∃ f b η f' b' η', Normal (.hol 1) χ f b 0 η ∧ Normal (.hol 11) χ' f' b' 0 η' ∧
  ¬IsDihedral b ∧ ¬IsDihedral b' ∧ ¬Twisted (fun v : RamanujanSelberg.Pl ℚ => b (nm v)) fun v => b' (nm v)

end MainClauses.ArithmeticGeometry.Joint
