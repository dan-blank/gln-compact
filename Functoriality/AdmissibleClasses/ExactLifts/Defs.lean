import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.ReductionStatement
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace AdmissibleClasses.E
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
structure A5 (k K L : Fld) where
  φ : Gal k →* alternatingGroup (Fin 5)
  sur : Function.Surjective φ
  c : alternatingGroup (Fin 5)
  orderFive : orderOf c = 5
  kK : k ≤ K
  KL : K ≤ L
  hL : ∀ g : Gal k, (g : G) ∈ Gal L ↔ φ g = 1
  hK : ∀ g : Gal k, (g : G) ∈ Gal K ↔ φ g ∈ Subgroup.zpowers c
section
variable {k K : Fld} [NumberField k] [NumberField K] {m : ℕ}
def Tame {x : Pt} (χ : Chr x) : Prop := Continuous χ ∧ ∀ a : x.Kˣ, ‖(a : x.K) - 1‖ < 1 → χ a = 1
end
section
variable (k K L : Fld) [NumberField k] [NumberField K] [NumberField L]
def Two (n : ℕ) (Z : Finset (AutomorphicTensorProduct.Pl Q0)) (u v : AutomorphicTensorProduct.Pl k) : Prop := und (rationals_le k) u ≠ und (rationals_le k) v ∧
  ∀ x, x = u ∨ x = v → SplitIn (rationals_le L) (und (rationals_le k) x) ∧ und (rationals_le k) x ∉ Z ∧ (n + 2 : ℝ) < SymplecticTransfer.qv x
variable {k K L}
end
end AdmissibleClasses.E
