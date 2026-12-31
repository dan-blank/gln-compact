import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.Configuration
import ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
import ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge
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

end ArtinSoluble.G.LayerInduction
