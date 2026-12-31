import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k : ℕ} {d σ : Y.Q} {V V' : ValuationSubring T.KK} {C : Subfield L.K}
variable (t t' e α L k)
def uu (V : ValuationSubring T.KK) : L.K := L.lm fun a => algebraMap _ _ (us t t' e α k V a)
def ww (V : ValuationSubring T.KK) : L.K := L.lm fun a => algebraMap _ _ (ws t t' e α k V a)
structure Fa (C : Subfield L.K) : Prop where
  ab : IsUnramifiedClassBasis T t t'
  ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)
  a0 : ∀ a, α a ≠ 0
  mem : ∀ x, x ∈ C ↔ ∃ a, L.Lc a x
  cl : IsClosed (C : Set L.K)
  alg : ∀ x, IsAlgebraic C x → x ∈ C
  cm : ∀ k V, AreApartOnHighLevels t t' k e.O V → IsCompatibleSequence (us t t' e α k V) ∧ IsCompatibleSequence (ws t t' e α k V)
  lc : ∀ a, IsCompatibleSequence a → ∃ x, L.Lc a x ∧ (∀ s, L.Lc (fun n => a (n - s)) (x ^ p ^ s)) ∧ (x ≠ 0 → ∀ᶠ n in atTop, ‖a n‖ ^ p ^ n = ‖x‖)
  ne : ∀ k V V', AreApartOnHighLevels t t' k e.O V → AreApartOnHighLevels t t' k e.O V' → AreApartOnHighLevels t t' k V V' → uu t t' e α L k V = uu t t' e α L k V' → ww t t' e α L k V ≠ ww t t' e α L k V'
  ge : ∃ ι, IsGenericPointOfLimitCurve t t' e α L ι 0
  up : ∀ ι k, IsGenericPointOfLimitCurve t t' e α L ι 0 → IsGenericPointOfLimitCurve t t' e α L ι k
variable {t t' e α L k}
end ProPGrothendieck.CurveTowers.U.M
