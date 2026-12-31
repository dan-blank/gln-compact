import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part34
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter Finset ProPGrothendieck.CurveTowers.U.V
section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {a b c d x y : K} {r : ℝ}
def hasSameLeadingTerm (a b : K) : Prop := ‖a - b‖ < ‖b‖
end
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k a : ℕ} {d σ : Y.Q} {C : Subfield L.K} {y : T.KK}
variable (s1 : t σ = 1) (s2 : t' σ = ofAdd 1)
include s1 s2
end ProPGrothendieck.CurveTowers.U.M
