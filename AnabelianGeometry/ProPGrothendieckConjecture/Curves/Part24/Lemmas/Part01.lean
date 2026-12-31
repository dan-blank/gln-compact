import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Filter ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (IsModelSubfield CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.W (Lw HasPowerOrderAt LiesOverCircle HoldsNearBoundary)
open ProPGrothendieck.CurveTowers.V (ClassHasNonvanishingForm HasRamifiedLayersOver)
open ProPGrothendieck.CurveTowers.X.E (NormsSupportedOn SurjectsOntoAllLevelsOver FreeClassesOnHighLevels EnoughLayersLemma CompleteConclusion)
open AbsoluteGrothendieck.L0 (Qb)
def ForAllGroupsWithCharacter (R : ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p), Lw Y → Subgroup Y.Q → (Y.Q →* Multiplicative ℤ_[p]) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (a b : Fin Y.g → Y.Q) (l : Lw Y) I (τ : Y.Q →* Multiplicative ℤ_[p]),
  IsProPSurfaceGroup p a b → l.U = ⊤ → (∀ d, l.τ d = τ d) → R p Y l I τ
def CompleteNormSupportLemma : Prop := ForAllGroupsWithCharacter fun p _ _ l I τ => ∀ (d : l.U.toSubgroup) e w, d.1 ∈ I → τ d = ofAdd 1 → l.IsNormCompatibleCuspidalFamily ⊤ d e w → (∃ a ∈ I, τ a = 1 ∧ ¬ (p : ℤ_[p]) ∣ e 0 a) → NormsSupportedOn I τ
def ForAllCompleteCurveDiscs (R : ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → IntermediateField (Qb p) T.KK → CurveTowers.T.L.ResidueDisc₂ T.KK → T.KK → Prop) : Prop :=
  A.P.ForAllCoversWithDerivation fun p _ Y T v D s => ∀ (ζ : ℕ → Qb p) (a b : Fin Y.g → Y.Q) W, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → IsProPSurfaceGroup p a b → T.IsFreeOnPlacesWithGenus Y.g → IsSmoothWithCoordinate v D (fx _ T.af ⊤) s → CurveTowers.T.L.IsDiscParameter₂ v D (fx _ T.af ⊤) W s →
    R p Y T v D ζ (fx _ T.af ⊤) W s
section
variable {p : ℕ} [Fact p.Prime] {Y : A.P.Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) (l : Lw Y)
def ClassWithFormAndTowers (V : OpenSubgroup Y.Q) (m' : T.KK) : Prop := A.P.DistinguishedElements T v ⊆ V ∧ m' ∈ fx (Qb p) T.af V ∧ v m' ≤ 1 ∧ ∃ e₀ : V.toSubgroup →* Multiplicative ℤ_[p], IsLeadApproximation T v D ζ e₀ m' 1 ∧
  ∀ d : l.U.toSubgroup, l.τ d = ofAdd 1 → d.1 ∈ V → ∃ e w, l.IsNormCompatibleCuspidalFamily V d e w ∧ ∀ c, (e₀ c).toAdd = e 0 c
variable (ϱ : ℕ → Qb p) (X : T.KK) (n : ℕ)
end
def CircleAuxiliaryStatement₂ : Prop := ForAllCompleteCurveDiscs fun p _ _ T v D ζ L W s => ∀ l m k (e : B.CharacterLevelSubgroup₂ l.τ k →* Multiplicative ℤ_[p]) ξ C, ClassHasNonvanishingForm T v D ζ W s l m → IsLeadApproximation T v D ζ e ξ (v ξ) → HasPowerOrderAt T v D L W s ξ C 0 →
  ∃ κ : Qb p, ‖κ‖ = v ξ ∧ ∀ (ϖ : Qb p) w, ϖ ≠ 0 → ‖ϖ‖ < 1 → LiesOverCircle T W s ‖ϖ‖ w → IsLeadApproximation T w D ζ e (algebraMap _ _ κ) ‖κ‖
def CompleteCurveBoundary : Prop := ForAllCompleteCurveDiscs fun p _ Y T v D ζ L W s => ∀ ξ ∈ L, (W.valuation ξ < 1 → HoldsNearBoundary T W s (· ξ < 1)) ∧ ∀ e : (⊤ : OpenSubgroup Y.Q).toSubgroup →* Multiplicative ℤ_[p], IsLeadApproximation T v D ζ e ξ 1 → ∃ ρ < 1, HoldsNearBoundary T W s (IsLeadApproximation T · D ζ e ξ ρ)
end ProPGrothendieck.CurveTowers.X
