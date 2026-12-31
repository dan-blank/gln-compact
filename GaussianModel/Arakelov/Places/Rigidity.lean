import GaussianModel.Arakelov.Places.DiagonalTransport
import GaussianModel.Foundations.Moduli.Tripod.PlaneConstruction

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Moduli Lin.Sub Filter Topology GaussianVarieties.Pascal RankTwoForms.Planes Set
open Maass (Scale AllFields)
open GaussianFoundations.Moduli.Tripod (Leg Plane RankedSubquotient tri tri_le_add)
open RankTwoForms.Integers.Pascal.Intrinsic (stair)
variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} {M : Width τ} [M.Linear] (F G : Frame W M) {ε δ : ℝ} {S : Set Site} {n : ℕ}
  (y : L.Sub Unit →o Ω.Sub Unit)

structure Keeps (S : Set Site) (δ : ℝ) : Prop where
  on (m) : On S (y (step F.toActs m))
  loss (t a c) : rk (y (step F.toActs (none, t)) ⊓ y (step F.toActs (some 0, a)) ⊓ y (step F.toActs (some 1, c))) ≤
    rk (step F.toActs (none, t) ⊓ step F.toActs (some 0, a) ⊓ step F.toActs (some 1, c)) + δ

variable {F G y} (r : ∀ X, rk (y X) = rk X)

include r

end Arakelov.Places
