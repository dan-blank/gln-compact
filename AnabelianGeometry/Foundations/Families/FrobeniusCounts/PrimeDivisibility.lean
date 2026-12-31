import AnabelianGeometry.Foundations.Families.FrobeniusCounts.FiniteData
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves
noncomputable section
open Classical
namespace PadicSections.G.FrobeniusCount
section
open PadicSections.B
section Cv
variable {k F : Type} [Field k] [Field F] [Algebra k F]
def pc (y : HPlace k F) : Pic k F := QuotientAddGroup.mk (Finsupp.single y 1)
def Cor (u : Pic k F →+ Pic k F) : Prop :=
  ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra k (E i)), (∀ i, IsFunField k (E i)) ∧
    ∃ (a b : ∀ i, F →ₐ[k] E i) (c : Fin r → ℤ), ∀ (D : HDiv k F) (D' : ∀ i, HDiv k (E i)) (D'' : Fin r → HDiv k F),
      (∀ i, ZarhinThetaJacobians.IsDivisorPullback₂ (a i) D (D' i) ∧ ZarhinThetaJacobians.IsDivisorPushforward (b i) (D' i) (D'' i)) →
        u (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ i, c i • D'' i)
structure PicardQuotientWithFrobenius (s : ConstantPreservingAut₃ k F) where
  B : Type
  [ag : AddCommGroup B]
  π : Pic k F →+ B
  S : AddMonoid.End B
  u : Pic k F →+ Pic k F
  y₀ : HPlace k F
  on : Function.Surjective π
  cor : Cor u
  fx : HPlace.push s y₀ = y₀
  ker : π.ker = (((DegreeZeroDivisors k F).map (QuotientAddGroup.mk' (Prin k F))).map u) ⊔ AddSubgroup.zmultiples (pc y₀)
  eqv : ∀ x, π (Pic.push s x) = S (π x)
attribute [instance] PicardQuotientWithFrobenius.ag
end Cv
end
end PadicSections.G.FrobeniusCount
namespace PadicSections.G.FrobeniusCount
open PadicSections.B PadicSections.G.Mv Filter
structure T3 (k : Type) [Field k] where
  T : Type
  T' : Type
  [fT : Field T]
  [fT' : Field T']
  [iT : Algebra k T]
  [iT' : Algebra k T']
  G : Type
  [gP : Group G]
  d : G →* Multiplicative ℤ
  ρ : G →* RingAut T
  ρ' : G →* RingAut T'
attribute [instance] T3.fT T3.fT' T3.iT T3.iT' T3.gP
def TorsionPrimeTo (A : Type) [AddCommGroup A] (Sg : Set ℕ) : AddSubgroup A :=
  AddSubgroup.closure {x | ∃ a : ℕ, 0 < a ∧ (∀ r ∈ Sg, ¬ r ∣ a) ∧ a • x = 0}
namespace T3
variable {k : Type} [Field k] (A : T3 k)
abbrev X (N : Subgroup A.G) := fx k A.ρ N
abbrev Y (N : Subgroup A.G) := fx k A.ρ' N
abbrev PicardMapModTorsion (Sg : Set ℕ) := ∀ N, Pic k (A.X N) →+ Pic k (A.Y N) ⧸ TorsionPrimeTo (Pic k (A.Y N)) Sg
end T3
end PadicSections.G.FrobeniusCount
