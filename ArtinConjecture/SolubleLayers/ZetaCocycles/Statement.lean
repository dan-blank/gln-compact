import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Defs

noncomputable section

namespace ArtinSoluble.Z

open Polynomial Ultra

variable {p : ℕ} [Fact p.Prime]

def IsPrimeDegreeGaloisExt (L L₁ : LimitField p) : Prop := IsGaloisExt L.toSubgroup L₁ ∧ (L₁.toSubgroup.relIndex L).Prime

def Reached (D : R.Setting p) (L : LimitField p) : Prop := Relation.ReflTransGen IsPrimeDegreeGaloisExt D.K L ∧ ¬ L ≤ D.K1

theorem reached_K (D : R.Setting p) : Reached D D.K :=
  ⟨.refl, fun h => by simpa using (D.mem_Kω.1 (D.K1_le_Kω (h D.σ_mem_K))).2⟩

def RootsPow {A : Type} [CommRing A] (f : ℕ) (P Q : A[X]) : Prop :=
  ∀ (k : Type) [Field k] (j : A →+* k) (a : Multiset k), P.map j = ofRoots a → Q.map j = ofRoots (a.map (· ^ f))

structure Tower (B : Base p) (D : R.Setting p) (Λ : Type) [CommRing Λ] where
  fam : ∀ L, Reached D L → Family B L Λ
  rank : ∀ L h, (fam L h).N = p
  level : ∀ L h, (fam L h).S₀ = pPlaces p ∪ D.R
  bc : ∀ L h, ∃ d ∈ nonZeroDivisors Λ, ∀ x ∈ (fam _ (reached_K D)).pts, x d ≠ 0 →
    x ∈ (fam L h).pts ∧ ∀ᶠ m in NatHyperfilter, ((fam _ (reached_K D)).π x m).IsBC ((fam L h).π x m)
  roots : ∀ (L : LimitField p) h, ∀ w ∉ pPlaces p ∪ D.R, RootsPow (w.resDeg L / w.resDeg D.K) ((fam _ (reached_K D)).H w) ((fam L h).H w)
  measures : ∀ L h, (fam L h).HasMeasures
  polarised : ∀ L h, (∀ g ∈ L, D.c * g * D.c⁻¹ ∈ L) → D.c * D.c ∈ L → (fam L h).Polarised D.c

end ArtinSoluble.Z
