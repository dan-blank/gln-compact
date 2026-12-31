import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part29
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part18
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.InvolutionLevel

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion (valuation_map_lt_one_iff_of_mem_iff₂ valuation_map_eq_one_iff)
variable {p : ℕ} [hp : Fact p.Prime]
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable (T v x) in
def oneBranchPlaceInDisc (O : Subgroup Y.Q) : Prop := ∀ W V V' d d', IsSpecialFibrePoint₂ p v W → PlaceLiesInResidueDisc (fx (Qb p) T.af O) x W V → PlaceLiesInResidueDisc (fx (Qb p) T.af O) x W V' → d ≠ 1 → Kv (T.af d) V → d' ≠ 1 → Kv (T.af d') V' →
  ∀ a ∈ fx (Qb p) T.af O, a ∈ V' ↔ a ∈ V
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
include na vc
end ProPGrothendieck.CurveTowers.A.P
