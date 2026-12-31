import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part48
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part24
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part53
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part18
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.InvolutionLevel
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CharacterLifting.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part29

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity p0S mem_iff_mem_of_pow_sub_lt_one specializes_mono_field p0_mv p0_cg place_lies_in_unique_disc place_smul_of_place exists_act_eq_primitiveRoot_pow_smul exists_conj_valuationSubring_of_eq_on_fixedField)
open ProPGrothendieck.CurveTowers.O (eq_Z)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
def p0U (_ : p0B T v D x X A r ρ) (V : ValuationSubring T.KK) (w : ValuationSubring X.E) : Prop := IsPlaceTrivialOnConstants (Qb p) V ∧ IsPlaceTrivialOnConstants X.k w ∧ ∀ W, IsSpecialFibrePoint₂ p v W → (∀ a : A, a.1 ∈ W ↔ r a ∈ w) → PlaceLiesInResidueDisc (fx (Qb p) T.af ρ.ker) x W V
variable {V V' W W' : ValuationSubring T.KK} {w w' : ValuationSubring X.E} {O : OpenSubgroup Y.Q} {y : T.KK}
include h
variable (ds : CurveTowers.A.P.OrdinaryDiscs)
include ds
end ProPGrothendieck.CurveTowers.W
