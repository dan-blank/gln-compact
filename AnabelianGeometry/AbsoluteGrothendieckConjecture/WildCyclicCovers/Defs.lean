import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Statement

namespace AbsoluteGrothendieck.WildCyclicCovers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial BoundedContinuousFunction
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section Aff
variable {K κ : Type} [Field K] [Field κ] {Y : Cv K} {C : Cv κ}
open Classical in
def rdD (A : Set (Place K Y.F)) (red : Place K Y.F → Place κ C.F) (inf : Place κ C.F) (D : Dv K Y.F) : Dv κ C.F :=
  Finsupp.mapDomain red (D.filter fun P : Place K Y.F => P ∈ A) -
    Finsupp.single inf (deg (D.filter fun P : Place K Y.F => P ∈ A))
def Aff (A : Set (Place K Y.F)) (red : Place K Y.F → Place κ C.F) (inf : Place κ C.F) : Prop :=
  (∀ W : Place κ C.F, W ≠ inf ↔ ∃ P ∈ A, red P = W) ∧
    ∀ (h : Y.F) (D : Dv K Y.F), IsDiv Y h D → ∃ hb : C.F, IsDiv C hb (rdD A red inf D)
end Aff

section Cov
variable {K : Type} [Field K]
structure Cy (X : Cv K) (N : ℕ) (x : J X) (f : X.F) (ω : K) where
  Y : Cv K
  i : X.F →ₐ[K] Y.F
  y : Y.F
  σ : RingAut Y.F
  addOrderOf_x : addOrderOf x = N
  dv : ∃ E : Dv K X.F, Rep x E ∧ IsDiv X f (N • E)
  pw : y ^ N = i f
  gen : IntermediateField.adjoin K (Set.range i ∪ {y}) = ⊤
  co : i (algebraMap (RatFunc K) X.F RatFunc.X) = algebraMap (RatFunc K) Y.F RatFunc.X
  deck : Deck i y ω σ
  prim : IsPrimitiveRoot ω N
def Cy.Lift {X : Cv K} {N : ℕ} {x : J X} {f : X.F} {ω : K} (c : Cy X N x f ω) (σ₀ : RingAut X.F) (h : X.F)
    (s : RingAut c.Y.F) : Prop := (∀ a : X.F, s (c.i a) = c.i (σ₀ a)) ∧ s c.y = c.i h * c.y
variable (l : ℕ) [Fact l.Prime]
end Cov

end
end AbsoluteGrothendieck.WildCyclicCovers
