import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.RankBijectivityStatement

noncomputable section

namespace PadicSections.G
namespace GenBCGlue

open B

def Hyp (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb) : Prop :=
  p.Prime ∧ l.Prime ∧ l ≠ p ∧ UltralimitFunctionField.PicAll ∧ CharP ka p ∧ IsAlgClosed ka ∧ IsAlgClosed A' ∧
    HR.IsHyperbolicCurveData ka Lb Ab g Sb

def Cons (g : ℕ) {n : ℕ} (ka Lb Ab A' L' A'' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] [Field L'] [Field A''] [Algebra A' L']
    [Algebra L' A''] (Sb : Fin n → HPlace ka Lb) (S' : Fin n → HPlace A' L') (jL : Lb →+* L') :
    Prop :=
  HR.IsHyperbolicCurveData A' L' A'' g S' ∧
    (∀ c : ka, jL (algebraMap ka Lb c) = algebraMap A' L' (algebraMap ka A' c)) ∧
    IntermediateField.adjoin A' (Set.range jL) = ⊤ ∧
    (∀ i, (S' i).1.comap jL = (Sb i).1) ∧
    ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v → LinearIndependent A' (fun i => jL (v i))

def StepCons : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∃ (L' A'' : Type) (_ : Field L') (_ : Field A'') (_ : Algebra A' L') (_ : Algebra L' A'')
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL

def ExistsTowerMapOverBaseChange : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∀ (L' A'' : Type) [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL →
    ∃ j : twT ka Lb Ab l (Set.range Sb) →+* twT A' L' A'' l (Set.range S'),
      ∀ x : Lb, j (algebraMap Lb _ x) = algebraMap L' _ (jL x)

def StepRes : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∀ (L' A'' : Type) [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL →
    ∀ j : twT ka Lb Ab l (Set.range Sb) →+* twT A' L' A'' l (Set.range S'),
      (∀ x : Lb, j (algebraMap Lb _ x) = algebraMap L' _ (jL x)) →
    ∃ r : towerGaloisGroup₂ A' L' A'' l (Set.range S') →* towerGaloisGroup₂ ka Lb Ab l (Set.range Sb),
      Continuous r ∧ Function.Surjective r ∧ (∀ σ a, j (r σ a) = σ (j a)) ∧
      ∀ i (W' : towerPlace A' L' A'' l (Set.range S')), twOverSet A' L' {S' i} _ W'.1 →
        ∃ W : towerPlace ka Lb Ab l (Set.range Sb), twOverSet ka Lb {Sb i} _ W.1 ∧
          (twStab W').map r = twStab W

def StepRank : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∀ (L' A'' : Type) [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL →
    ∀ j : twT ka Lb Ab l (Set.range Sb) →+* twT A' L' A'' l (Set.range S'),
      (∀ x : Lb, j (algebraMap Lb _ x) = algebraMap L' _ (jL x)) →
    ∀ r : towerGaloisGroup₂ A' L' A'' l (Set.range S') →* towerGaloisGroup₂ ka Lb Ab l (Set.range Sb),
      Continuous r → Function.Surjective r → (∀ σ a, j (r σ a) = σ (j a)) →
    ∀ H : Subgroup (towerGaloisGroup₂ ka Lb Ab l (Set.range Sb)), IsOpen (H : Set (towerGaloisGroup₂ ka Lb Ab l (Set.range Sb))) →
      Finite (GenModLHom l H) ∧ Nat.card (GenModLHom l (H.comap r)) = Nat.card (GenModLHom l H)

def StepProL : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∀ (L' A'' : Type) [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL →
    PadicSections.IsProP l (towerGaloisGroup₂ A' L' A'' l (Set.range S')) ∧ PadicSections.IsProP l (towerGaloisGroup₂ ka Lb Ab l (Set.range Sb))

def StepHomeo : Prop :=
  ∀ (l n : ℕ) (ka Lb Ab A' L' A'' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
    (Sb : Fin n → HPlace ka Lb) (S' : Fin n → HPlace A' L'),
    Algebra.IsAlgebraic Lb Ab → Algebra.IsAlgebraic L' A'' →
    ∀ r : towerGaloisGroup₂ A' L' A'' l (Set.range S') →* towerGaloisGroup₂ ka Lb Ab l (Set.range Sb),
      Continuous r → Function.Bijective r →
      ∃ res : towerGaloisGroup₂ A' L' A'' l (Set.range S') ≃ₜ* towerGaloisGroup₂ ka Lb Ab l (Set.range Sb),
        ∀ σ, res σ = r σ

def StepAut : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∀ (L' A'' : Type) [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL →
    ∀ (θ : Lb ≃+* Lb) (γ : A' ≃+* A'),
      (∀ c : ka, ∃ c' : ka, θ (algebraMap ka Lb c) = algebraMap ka Lb c' ∧
        γ (algebraMap ka A' c) = algebraMap ka A' c') →
      (∀ c' : ka, ∃ c : ka, θ (algebraMap ka Lb c) = algebraMap ka Lb c') →
      (∀ i, (Sb i).1.comap θ.toRingHom = (Sb i).1) →
      ∃ θ' : L' ≃+* L', (∀ a, θ' (algebraMap A' L' a) = algebraMap A' L' (γ a)) ∧
        (∀ x, θ' (jL x) = jL (θ x)) ∧
        (∀ θ'' : L' ≃+* L', (∀ a, θ'' (algebraMap A' L' a) = algebraMap A' L' (γ a)) →
          (∀ x, θ'' (jL x) = jL (θ x)) → θ'' = θ')

def StepKeep : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∀ (L' A'' : Type) [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL →
    ∀ j : twT ka Lb Ab l (Set.range Sb) →+* twT A' L' A'' l (Set.range S'),
      (∀ x : Lb, j (algebraMap Lb _ x) = algebraMap L' _ (jL x)) →
    ∀ (θ : Lb ≃+* Lb) (γ : A' ≃+* A'),
      (∀ c : ka, ∃ c' : ka, θ (algebraMap ka Lb c) = algebraMap ka Lb c' ∧
        γ (algebraMap ka A' c) = algebraMap ka A' c') →
      (∀ c' : ka, ∃ c : ka, θ (algebraMap ka Lb c) = algebraMap ka Lb c') →
      (∀ i, (Sb i).1.comap θ.toRingHom = (Sb i).1) →
    ∀ θ' : L' ≃+* L', (∀ a, θ' (algebraMap A' L' a) = algebraMap A' L' (γ a)) →
      (∀ x, θ' (jL x) = jL (θ x)) →
    ∀ ψ : twT A' L' A'' l (Set.range S') ≃+* twT A' L' A'' l (Set.range S'),
      (∀ y : L', ψ (algebraMap L' _ y) = algebraMap L' _ (θ' y)) →
      ∀ a, ∃ b, ψ (j a) = j b

structure Steps : Prop where
  cons : StepCons
  j : ExistsTowerMapOverBaseChange
  res : StepRes
  rank : StepRank
  proLStep : StepProL
  homeo : StepHomeo
  aut : StepAut
  keep : StepKeep

end GenBCGlue
end PadicSections.G
