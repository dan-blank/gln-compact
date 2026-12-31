import Mathlib

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section RatFun

variable {k : Type*} [Field k] [CharZero k]

def ratDeriv (g : RatFunc k) : RatFunc k :=
  algebraMap k[X] (RatFunc k) (derivative g.num * g.denom - g.num * derivative g.denom) /
    (algebraMap k[X] (RatFunc k) g.denom) ^ 2

def poleOrd (p : k[X]) (g : RatFunc k) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors g.denom).count p

def ordAt (p : k[X]) (g : RatFunc k) : ℤ :=
  ((UniqueFactorizationMonoid.normalizedFactors g.num).count p : ℤ) -
    ((UniqueFactorizationMonoid.normalizedFactors g.denom).count p : ℤ)

def poleCofactor (p : k[X]) (g : RatFunc k) : k[X] :=
  g.denom /ₘ p ^ poleOrd p g

def IsPrincipalNum (p : k[X]) (g : RatFunc k) (R : k[X]) : Prop :=
  R.degree < (p ^ poleOrd p g).degree ∧ p ^ poleOrd p g ∣ g.num - R * poleCofactor p g

def principalNum (p : k[X]) (g : RatFunc k) : k[X] :=
  if h : ∃ R : k[X], IsPrincipalNum p g R then h.choose else 0

def res (p : k[X]) (g : RatFunc k) : k :=
  (principalNum p g).coeff ((p ^ poleOrd p g).natDegree - 1)

def resInfty (g : RatFunc k) : k :=
  -((g.num %ₘ g.denom).coeff (g.denom.natDegree - 1))

def ratMap (L : Type*) [Field L] [Algebra k L] (g : RatFunc k) : RatFunc L :=
  algebraMap L[X] (RatFunc L) (g.num.map (algebraMap k L)) /
    algebraMap L[X] (RatFunc L) (g.denom.map (algebraMap k L))

end RatFun

section FunField

variable (k : Type*) [Field k] [CharZero k] (F : Type*) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def Place : Type _ :=
  {V : ValuationSubring F // (∀ c : k, algebraMap k F c ∈ V) ∧ V ≠ ⊤}

variable {k F}

def LiesOver (V : Place k F) (p : k[X]) : Prop :=
  V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) < 1

def LiesOverInfty (V : Place k F) : Prop :=
  1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X)

def liesOverInfty_iff : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F),
    LiesOverInfty V ↔ ¬ ∃ p : k[X], p.Monic ∧ Irreducible p ∧ LiesOver V p

def baseRes (V : Place k F) (g : RatFunc k) : k :=
  if h : ∃ p : k[X], p.Monic ∧ Irreducible p ∧ LiesOver V p then res h.choose g
  else resInfty g

def IsCut (V : Place k F) (f e : F) : Prop :=
  ((e - 1) * f ∈ V.1 ∧ algebraMap (RatFunc k) F RatFunc.X ^ 2 * ((e - 1) * f) ∈ V.1) ∧
    ∀ W : Place k F, W ≠ V →
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) →
        e * f ∈ W.1 ∧ algebraMap (RatFunc k) F RatFunc.X ^ 2 * (e * f) ∈ W.1

def placeResidue (V : Place k F) (f : F) : k :=
  if h : ∃ e : F, IsCut V f e then baseRes V (Algebra.trace (RatFunc k) F (h.choose * f))
  else 0

def ExtendsRatFuncDeriv (D : Derivation k F F) : Prop :=
  ∀ g : RatFunc k, D (algebraMap (RatFunc k) F g) = algebraMap (RatFunc k) F (ratDeriv g)

variable (k F) in
def dx : Derivation k F F :=
  if h : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D then h.choose else 0

def IsUnif (V : Place k F) (t : F) : Prop :=
  t ≠ 0 ∧ V.1.valuation t < 1 ∧ ∀ a : F, V.1.valuation a < 1 → V.1.valuation a ≤ V.1.valuation t

def IsRegularAt (V : Place k F) (f : F) : Prop :=
  ∃ t : F, IsUnif V t ∧ dx k F t ≠ 0 ∧ f / dx k F t ∈ V.1

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
