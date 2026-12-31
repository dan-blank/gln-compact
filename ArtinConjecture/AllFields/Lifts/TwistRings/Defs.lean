import ArtinConjecture.AllFields.Lifts.WordAlgebra.Defs
import ArtinConjecture.AllFields.Lifts.Patterns.LiftDefs
import ArtinConjecture.AllFields.BaseChange.Towers.Euler
import ArtinConjecture.AllFields.Lifts.Hypotheses
import ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
noncomputable section
namespace ArtinAllFields.GaloisLifts.TwistRingValuations
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules Gal WordAlgebraLifts
open LiftingRing (𝒴 pt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : LiftingRing.Base F} {S : F.Lev} {n : ℕ} {O Γ B κ 𝒪 Λ C A R k : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [IsCNL B] [Field κ] [CommRing 𝒪] [CommRing Λ] [Algebra 𝒪 Λ]
  [CommRing C] [CommRing A] [CommRing R] [Field k] {Pa : Patched E O}

variable (b S n Γ B κ Pa) in
structure Site where
  δ : S.Tor (n + 1) →ₜ* Γ
  ρ : Γ →ₜ* S.Tor (n + 1)
  χ : S.LevelClassGroup →ₜ* Γ
  x : Pt O Γ B
  r : B →+* κ
  o : 𝒴 n b S →+* κ
  o' : 𝒴 (n + 1) b S →+* κ
  S₁ : F.Lev
  φ : b.null → F.G
  z₁ : List (S₁.LevelClassGroup → Iwasawa O Γ)
  z : FreeMonoid (Letter S O Γ)
  e : (HeckeCohomologyModule S Pa δ x).E
  inputs : ∃ Th : Theory E O, Inputs Pa Th
  baseCondition₂ : StandingHypotheses₃ S Pa δ x
  f1 : F.F1
  deep : ∃ w ∈ S, w.IsDeep F.G
  polar : S.Polar
  polar₁ : S₁.Polar
  fixed : ∀ v ∈ S.primes, ¬ Wild v → ¬ Deep v → v.place.IsFixed
  frobs : LiftPatterns.IsFrobeniusFamily b φ
  ρ_δ : ∀ t, ρ (δ t) = t
  ρ_χ : ∀ c, ρ (χ c) = 1
  surj : Function.Surjective r
  trunc : LiftingRing.IsTrunc o' o
  null : LiftingRing.IsNull S₁ o
  null' : LiftingRing.IsNull S₁ o'
  unob : ∃ G S₀, LiftingRing.IsUnobstructed₄ G S₀ o ∧ LiftingRing.IsUnobstructed₄ G S₀ o'
  big : ∀ v ∈ b.null, 2 * (n + 1) < LiftingRing.Δ v
  centre : ((x.map r).pull δ).zp = LiftingRing.sumPt o S
  next : ((x.map r).pull χ).zp = (LiftingRing.sumPt o' S).pull (S.glob (.last _))
  cont : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (j : A →+* κ) (x₀ : Pt O Γ A) (f : 𝒴 (n + 1) b S →+* A),
    IsLocalHom x₀ ∧ IsLocalHom f ∧ x₀.map j = x.map r ∧ j.comp f = o'
  unit : ∀ l ∈ z.toList, IsUnit (x (integ (Pa.tail δ le_rfl 0) l.1))
  le : S₁ ≤ S
  adapted : Pa.IsAdapted (δ.comp (S₁.toTor S _ le_rfl)) x.centre x.centre z₁
  lift : List.Forall₂ (fun l l' => WordAlgebraLifts.IsLift δ le l l'.1) z₁ z.toList
  isFitting : IsFit B ((HeckeCohomologyModule S Pa δ x).act (mon B z)) e

namespace Site
variable (X : Site b S n Γ B κ Pa)

abbrev M := HeckeCohomologyModule S Pa X.δ X.x
def t : Γ →* B := (X.x : Iwasawa O Γ →+* B).toMonoidHom.comp (of O)
def off : Set Γ := {γ | ∀ v : S.primes, v.1 ∈ b.null → ∀ i, S.proj v (X.ρ γ i) = 1}
end Site

variable (S) in
def classesKilledByTypedTwists : Set S.LevelClassGroup := S.art '' {a | IsOfFinOrder a ∧ ∀ v : S.primes, ¬ Wild v.1 → ¬ Deep v.1 → S.proj v a ^ F.q = 1}

variable [Algebra (WittVector p κ) 𝒪]

variable (𝒪 Λ) in
structure Fam (X : Site b S n Γ B κ Pa) where
  f : 𝒴 n b S →+* Λ
  r : Λ →+* κ
  ξ : Γ →* Λ
  ω : b.null → Fin (n + 1) → 𝒪
  roots : ∀ v ∈ S.primes, ¬ Wild v → ¬ Deep v → ∃ ζ : 𝒪, IsPrimitiveRoot ζ (LiftingRing.Δ v)
  r_witt : ∀ w : WittVector p κ, r (algebraMap 𝒪 Λ (algebraMap _ 𝒪 w)) = WittVector.constantCoeff w
  r_f : r.comp f = X.o
  r_ξ : ∀ γ, r (ξ γ) = X.r (X.t γ)
  chars : ∀ v ∈ X.S₁.primes, LiftingRing.CharsAt (pt f) (ξ.toHomUnits.comp X.δ.toMonoidHom) v
  typed : ∃ t : Γ →* 𝒪, (∀ γ, X.ρ γ = 1 → IsOfFinOrder γ → ξ γ = algebraMap 𝒪 Λ (t γ)) ∧ ∀ c ∈ classesKilledByTypedTwists S, t (X.χ c) = 1
  type : (LiftPatterns.base b X.φ (pt f)).IsType ω

variable {X : Site b S n Γ B κ Pa} (Y : Fam 𝒪 Λ X)

namespace Fam

abbrev base : LiftPatterns.Base b.null n Λ := LiftPatterns.base b X.φ (pt Y.f)

structure IsPair (q : Pt (𝒴 n b S) S.LevelClassGroup Λ) : Prop where
  lift : q.comp (algebraMap _ _) = Y.f
  chr : ∀ c, q (of _ c) = Y.ξ (X.χ c⁻¹)
  range : (Y.r.comp q).range ≤ X.o'.range

end Fam

variable (C) [IsLocalRing C] [Algebra Λ C]

end ArtinAllFields.GaloisLifts.TwistRingValuations
