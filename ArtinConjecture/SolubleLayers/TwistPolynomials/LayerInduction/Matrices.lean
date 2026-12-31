import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.Configuration
import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.Independence
import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Separation
import ArtinConjecture.SolubleLayers.TwistPolynomials.RealTwists.Families
import ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.GroupRing
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GaussRingEmbedding
import ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.AbelianExtensions
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum

section
variable {A A' F P : Type} [CommRing A] [CommRing A'] [Field F] [Fintype P] [DecidableEq P]

def dn (F : Type) [Field F] : F →+* DualNumber F := algebraMap _ _
@[simp] theorem dn_fst (x : F) : (dn F x).fst = x := rfl
@[simp] theorem dn_snd (x : F) : (dn F x).snd = 0 := rfl

variable {t : P → DualNumber F} (ht : ∀ i, (t i).fst = 0)
include ht

end

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {B Δ : Type} [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]
  [Fintype B] [DecidableEq B] {w : B → Place p} {cB : B → B} {Q : Gal D L L' Δ}

structure Mats (C : Ctx D) (Q : Gal D L L' Δ) (w : B → Place p) (cB : B → B) extends TwistConfiguration C Q w cB where
  g : Pair (B ⊕ Z) C.O
  M : Pair (B × Δ ⊕ Z) C.O
  en : enough (Fintype.card Δ * rk D L) ≤ Fintype.card {q // cB q = q}
  hg : ∀ e, pminor (g e) = C.A L χ (Sum.elim w z) e
  hM : ∀ e, pminor (M e) = C.A L' χ (Sum.elim (Q.up w) z) e
  situation_map_inc : IndependenceSetting c cB cZ (rk D L) (fun e => (g e).map C.inc) fun e => (M e).map C.inc
  situation_map_red : IndependenceSetting c cB cZ (rk D L) (fun e => (g e).map C.red) fun e => (M e).map C.red
  varies : ∀ e, Varies cB ((M e).map C.inc).toBlocks₁₁

end ArtinSoluble.G.LayerInduction
