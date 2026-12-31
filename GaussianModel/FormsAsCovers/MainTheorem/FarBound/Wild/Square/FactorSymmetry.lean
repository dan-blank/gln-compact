import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ThetaHalves

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open Filter Set Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField Counted Total Robustness Robustness.Bridge
open GaussianFoundations (Lin World)
open Diagonal.True (Fibred)
open scoped Grand.Volume

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}

def andLine {π : P' → P} (f : X.Hom X' (· ∘ π)) : X.Hom X'.line (· ∘ fun p => π p.1) where
  isPull := ⟨fun _ => .inl ⟨_, fun _ => rfl⟩, fun c => X'.toLine.isPull.convex (f.isPull.convex c)⟩
  change := f.change.trans X'.toLine.change
  exp n := (X'.toLine.exp n).comp (f.exp n)
  maps n := ⟨fun φ => (congrArg _ ((f.maps n).x φ)).trans ((X'.toLine.maps n).x _),
    ((X'.slow n).tendsto_emb_image_sections.comp (f.maps n).base).congr fun _ => image_image (up X') f.change.hom _⟩
  val n φ := (X'.toLine.val n _).trans (congrArg (· ∘ Prod.fst) (f.val n φ))
  weak := let ⟨⟨a, p, h⟩, b, q, k⟩ := And.intro f.weak X'.toLine.weak
    ⟨a * b, mul_pos p q, fun x => (h x.1).trans ((mul_le_mul_of_nonneg_left (k x) p.le).trans (mul_assoc ..).ge)⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (c : Polytopes.Ready L n)
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total c.𝓖 𝓗 S) (E : Source.Has.Embedding (W := T.source) (𝓖 := c.𝓖) (T.source.has (some true)) c.M (c.Θ.γ 0))

local notation "𝔠" => fun p => Pair.chain (Prod.fst (Total.place T p))

end FormsAsCovers.Summit.Far.Halves
