import ArtinConjecture.AllFields.EisensteinDivisor.Statement
import ArtinConjecture.AllFields.Assembly.GenericInitialPoint
noncomputable section
namespace ArtinAllFields.Top
open ArtinSoluble Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ}

variable (O) in
structure Rooted (n : ℕ) (b : Frame F) (S : F.Lev) : Type 1 where
  Z : Type
  [ringZ : CommRing Z]
  [isCompleteNoetherianLocal_Z : CA.IsCNL Z]
  π : Y n b S →+* Z
  [isLocal : IsLocalHom π]
  δ : Pt O (S.Tor (n + 1)) Z
  [δ_local : IsLocalHom δ]
  wild : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, δ.chr (S.emb i (S.loc v.place g)) = π ((upt n b S).δ v i g)
  chart : ∀ w ∈ S.primes, ¬ Wild w → ∀ i, δ.chr (S.emb i (S.loc w.place (tau w))) =
    1 + ∑ j, π ((upt n b S).η w j) * ((δ.chr (S.emb i (S.loc w.place (frob w))) : Z) - 1) ^ (j : ℕ)

attribute [instance] Rooted.ringZ Rooted.isCompleteNoetherianLocal_Z Rooted.isLocal Rooted.δ_local

structure Generic (Th : Theory E O) (n : ℕ) (b : Frame F) (S : F.Lev) : Type 1 extends Rooted O n b S where
  R : Type
  [ringR : CommRing R]
  [isCompleteNoetherianLocal_R : CA.IsCNL R]
  [domain : IsDomain R]
  [charZero : CharZero R]
  φ : Z →+* R
  injective : Function.Injective (φ ∘ π)
  x : Pt O (S.Tor (n + 1)) R
  eq : x = δ.map φ
  on : Th.IsPointOfSheet x
  chain : S.IsChain (S.ratios x.centre)
  interior : S.IsInterior x.chr
  distinct : ∀ w ∈ S.primes, ¬ Wild w → Function.Injective fun i => x.chr (S.emb i (S.loc w.place (frob w)))
  hecke : Th.Matches x ((upt n b S).map (φ ∘ π))

attribute [instance] Generic.ringR Generic.isCompleteNoetherianLocal_R Generic.domain Generic.charZero

end ArtinAllFields.Top
