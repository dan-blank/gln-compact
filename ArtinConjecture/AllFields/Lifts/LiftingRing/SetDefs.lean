import ArtinConjecture.AllFields.Lifts.LiftingRing.Defs
import ArtinConjecture.AllFields.Lifts.LiftingRing.LieAlgebra
import ArtinConjecture.AllFields.GaloisPoints.Restriction
import ArtinConjecture.AllFields.BaseChange.Main.Defs
import ArtinConjecture.AllFields.Monodromy.AmpleLevels
import ArtinConjecture.AllFields.Lifts.Twists.Defs
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble ArtinSoluble.CA Gal Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {n : ℕ} {O R R' k : Type} [CommRing O] [PComplete p O] [CommRing R] [CommRing R'] [Field k]
  {b : Base F} {S : F.Lev} (Γ : Subgroup (𝔾 p))

def Regular (P : GPt F n R) (v : F.Prime) : Prop := ∃ g ∈ Dec v, (P.mat g).charpoly.Separable

variable (b) in
structure IsChain (P : GPt F n k) : Prop where
  char : (p : k) = 0
  t : P.t = 0
  unr : ∀ v ∈ b.ram, P.x (tau v) = 1 ∧ P.x (sigma v) = 1
  distinct : ∀ v, Wild v ∨ Deep v ∧ v ∈ b.loose → P.Distinct v
  spans : P.Spans

abbrev LieAlgebraIndex (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1) ⊕ Fin n
def ad (t : Fin n → R) (y : Mat n R) : Matrix (LieAlgebraIndex n) (LieAlgebraIndex n) R := Lie.adj (Ot.of t y)

structure IsDualCo {ι : Type} [Fintype ι] (A : Type) [CommRing A] [Algebra A R] (S₀ S : F.Lev) (ρ : F.G → Matrix ι ι R) (y : F.G → ι → R) : Prop where
  mul : ∀ g h, y (g * h) = y g + y h ᵥ* ρ g⁻¹
  cont : IsCont A y
  unr : ∀ g ∈ inertiaOff F.G {w | w ∈ S₀ ∨ w ∈ S ∧ w.IsDeep F.G}, y g = 0
  new : ∀ v ∈ S.primes \ S₀.primes, Deep v → ∃ m, ∀ g ∈ Dec v, y g = m ᵥ* ρ g⁻¹ - m

structure IsUnobstructed₄ (S₀ : F.Lev) (z : 𝒴 n b S →+* k) : Prop where
  base : b.lev ≤ S₀
  le : S₀ ≤ S
  gamma : EnlargementTwists.IsKer Γ S₀
  gamma' : EnlargementTwists.IsKer Γ S
  homs : ∀ η ∈ S₀.homs (ZMod p), (∀ v ∈ S.primes \ S₀.primes, Deep v → η (frob v) = 0) → ∀ g : F.G, ↑g ∈ Γ → η g = 0
  char : (p : k) = 0
  wild : ∀ v, Wild v → (pt z).Distinct v
  regular : ∀ v ∈ b.loose ∪ S.primes \ S₀.primes, Deep v → Regular (pt z) v
  spans : Submodule.span k ((fun g => ((pt z).x g).y) '' {g | ↑g ∈ Γ}) = ⊤
  dual : letI := z.toAlgebra
    ∀ y, IsDualCo (𝒴 n b S) S₀ S (fun g => ad (pt z).t ((pt z).x g).y) y → ∃ m, ∀ g : F.G, ↑g ∈ Γ → y g = m ᵥ* ad (pt z).t ((pt z).x g⁻¹).y - m

variable (n b R) in
structure Fam where
  t : Fin n → R
  φ : b.ram → F.G
  frob : ∀ v : b.ram, v.1.place.IsFrob F.G (φ v)
  (Φ T Z : b.ram → El n R)

namespace Fam
variable (X : Fam n R b)
@[simps] def map (f : R → R') : Fam n R' b := ⟨f ∘ X.t, X.φ, X.frob, fun v => (X.Φ v).map f, fun v => (X.T v).map f, fun v => (X.Z v).map f⟩
def Ok : Prop := ∀ v : b.ram, IsTame b X.t v (X.φ v) (X.Φ v) (X.T v) (X.Z v)
structure Frames (P : GPt F n R) (u : b.ram → El n R) : Prop where
  t : P.t = X.t
  Φ : ∀ v, groupLaw₂ X.t (P.x (X.φ v)) (u v) = groupLaw₂ X.t (u v) (X.Φ v)
  T : ∀ v : b.ram, groupLaw₂ X.t (P.x (tau v.1)) (u v) = groupLaw₂ X.t (u v) (X.T v)
  Z : ∀ v : b.ram, groupLaw₂ X.t (P.x (sigma v.1)) (u v) = groupLaw₂ X.t (u v) (X.Z v)
structure Over (π : R →+* R') (z : 𝒴 n b S →+* R') (f : 𝒴 n b S →+* R) (u : b.ram → El n R) : Prop extends X.Frames (pt f) u where
  red : π.comp f = z
  one : ∀ v, (u v).map π = 1
end Fam

structure CharsAt {T : F.Lev} (P : GPt F n R) (δ : T.Tor (n + 1) →* Rˣ) (v : F.Prime) : Prop where
  wild : Wild v → ∀ g ∈ Dec v, ∀ i, δ (T.emb i (T.loc v.place g)) = P.δ v i g
  roots : ∀ g ∈ Dec v, (P.mat g).charpoly = ∏ i, (Polynomial.X - Polynomial.C (δ (T.emb i (T.loc v.place g))).1)

structure Under {T : F.Lev} (f : 𝒴 n b S →+* R) (x : Pt O (T.Tor (n + 1)) R) : Prop where
  chars : ∀ v ∈ T.primes, CharsAt (pt f) x.chr v
  finite : letI := f.toAlgebra; (Submodule.span (𝒴 n b S) (Set.range x.zp)).FG

def chars (z : 𝒴 n b S →+* R) (i : Fin (n + 1)) : F.G →* (𝒴 n b S ⧸ RingHom.ker z)ˣ :=
  Classical.epsilon fun χ : F.G →* (𝒴 n b S ⧸ RingHom.ker z)ˣ => ∀ g, (χ g).1 = Ideal.Quotient.mk _ ((universalLift n b S).χ i g)
def sumPt (z : 𝒴 n b S →+* R) (T : F.Lev) : Pt ℤ_[p] (T.Tor (n + 1)) R := (Pt.ofChr (algebraMap ℤ_[p] _) (T.sum (chars z))).map z.kerLift
def characterRatioPrime (z : 𝒴 n b S →+* R) (T : F.Lev) (i l : Fin (n + 1)) : Ideal T.Λ :=
  RingHom.ker (Pt.ofChr (algebraMap ℤ_[p] (𝒴 n b S ⧸ RingHom.ker z)) (T.desc (chars z i / chars z l)))

def Apart (P : GPt F n R) (v : F.Prime) : Prop :=
  ∀ I I' : Finset (Fin (n + 1)), I.card = I'.card → (∀ g ∈ Dec v, ∏ i ∈ I, P.χ i g = ∏ i ∈ I', P.χ i g) → I = I'

structure IsNull (S₁ : F.Lev) (o : 𝒴 n b S →+* k) : Prop extends IsChain b (pt o) where
  primes : S₁.primes = S.primes \ b.null
  null : ∀ v ∈ b.null, ∀ g ∈ Dec v, ((pt o).x g).y = 1
  seed : S₁.IsSeed (characterRatioPrime o S₁)
  chain : S₁.IsChain (characterRatioPrime o S₁)
  regular : S₁.IsRegularPt (RingHom.ker (sumPt o S₁))
  apart : ∀ v ∈ S₁.primes, Apart (pt o) v
  smooth : ∀ j : Fin n, BaseChange₃.SmoothOn S₁ (characterRatioPrime o S₁ j.castSucc j.succ) {η | η ∈ S₁.homs ℤ_[p] ∧ ∀ v, Wild v ∨ v ∈ b.ram → ∀ g ∈ Dec v, BaseChange₃.bar η g = 0}

end ArtinAllFields.GaloisLifts.LiftingRing
