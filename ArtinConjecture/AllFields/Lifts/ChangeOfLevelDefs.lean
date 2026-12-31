import ArtinConjecture.AllFields.Lifts.WordSequenceDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts
open ArtinSoluble Fld Iwasawa CyclicPatchedModules Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O κ : Type} [CommRing O] [IsCoef p O] [Field κ]

def tan {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] (I : Ideal (Stalk p κ Γ)) (X : Set Γ) : Submodule κ (Γ → κ) :=
  .span κ {η | (∀ t ∈ X, η t = 0) ∧ ∃ f : Stalk p κ Γ →+* DualNumber κ, I ≤ RingHom.ker f ∧
    (∀ w, f (algebraMap _ _ w) = .inl (WittVector.constantCoeff (p := p) w)) ∧ ∀ t, f (of _ t) = 1 + .inr (η t)}

structure Tower (L : ℕ → Fld E) (S : (L 0).Lev) (n M : ℕ) where
  le : ∀ k, L k ≤ L 0
  ψ : (L 0).G → ZMod (p ^ M)
  hom : ψ ∈ S.homs _
  prec : n ≤ M
  mem_iff : ∀ k ≤ n, ∀ g : (L 0).G, ↑g ∈ (L k).G ↔ (p : ZMod (p ^ M)) ^ k ∣ ψ g
  normal : ∀ g : (L 0).G, ∀ a ∈ (L n).G, (g : 𝔾 p) * a * (g : 𝔾 p)⁻¹ ∈ (L n).G
  f1 : ∀ k ≤ n, (L k).F1
  ample : ∀ k ≤ n, (S.above (le k)).Ample
  B : Finset (L 0).Prime
  R : Finset (L 0).Prime
  R_le : R ⊆ B
  B_le : B ⊆ S.primes
  split : ∀ v ∈ S.primes \ B, v.place ∉ pPlaces p ∧ ∀ g : (L 0).G, ↑g ∈ v.place.D → ψ g = 0
  nonsplit : ∀ v ∈ B, ¬ v.place.IsDeep (L 0).G ∧ ∃ g : (L 0).G, ↑g ∈ v.place.D ∧ ψ g = 1
  ram : ∀ v ∈ R, v.place ∉ pPlaces p ∧ ∃ g : (L 0).G, ↑g ∈ v.place.I ∧ ψ g = 1
  tors : ∀ v ∈ B \ R, ∀ g : (L 0).G, ↑g ∈ v.place.D → IsOfFinOrder (cl v.D Set.univ g) → ψ g = 0
  φ : (L 0).Prime → 𝔾 p
  frob : ∀ v ∈ R, v.place.IsFrob (L n).G (φ v)
  v₀ : (L 0).Prime
  v₀_mem : v₀ ∈ B \ R
  g₀ : (L 0).G
  g₀_mem : ↑g₀ ∈ v₀.place.D
  ψ_g₀ : ψ g₀ = 1
  tame : ∃ w ∈ S, w ∉ pPlaces p

namespace Tower
variable {L : ℕ → Fld E} {S : (L 0).Lev} {n M N : ℕ} (T : Tower L S n M)

variable (N) in
abbrev Tor (k : ℕ) : Type := TorOf T.le S (N + 1) k

def gal : T.Tor N n →ₜ* T.Tor N n := torMap _ ((S.above (T.le n)).levelConjugationHom (S.above (T.le n)) T.g₀ (T.normal _))

end Tower

end ArtinAllFields.GaloisLifts
