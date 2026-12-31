import ArtinConjecture.AllFields.PatchedComplexes.Measures.Support
noncomputable section
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {R : Type} [CommRing R] (δ : S.Tor (n + 1) → R) (I : Ideal R) (L' g : R)

def kill (P : S.Tor (n + 1) → Prop) : Ideal R := .span ((δ · - 1) '' {t | IsOfFinOrder t ∧ P t})

def locus : Ideal R := I ⊔ kill δ fun _ => True

def twistDiamond (v : F.Prime) (τ : v.H) : R := δ (S.emb (Fin.last n) (S.incl v τ)) - 1

def thick (v : S.primes) (τ : v.1.H) (k : ℕ) : Ideal R := I ⊔ kill δ (fun t => t (Fin.last n) v = 1) ⊔ Ideal.span {twistDiamond δ v τ ^ (k + 1)}

structure Collides (v : S.primes) (τ : v.1.H) (c : Finset (Fin n)) : Prop where
  fixed : v.1.place.IsFixed
  tame : v.1.place ∉ pPlaces p
  onto : ∀ t, ∃ a ∈ S.U, a v = t
  gen : ∀ t, IsOfFinOrder t → t ∈ Subgroup.zpowers τ
  big : F.q * (n + 1) ^ 2 ≤ orderOf τ
  coll : ∀ i ∈ c, ∀ t, δ (S.emb i.castSucc (S.incl v t)) - δ (S.emb (Fin.last n) (S.incl v t)) ∈ locus δ I
  eq : thick δ I v τ c.card ⊔ Ideal.span {L'} = thick δ I v τ c.card ⊔ Ideal.span {twistDiamond δ v τ ^ c.card * g}

end ArtinAllFields.GaloisLifts.LinkedCharacters
