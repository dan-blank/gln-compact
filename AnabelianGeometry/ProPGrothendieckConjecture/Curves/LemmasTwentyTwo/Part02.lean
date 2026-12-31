import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (DistinguishedElements IsModelSubfield CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.CurveTowers.W (Lw SubgroupPairCondition₂ HasPowerOrderAt LiesOverCircle HoldsNearBoundary)
open AbsoluteGrothendieck.L0 (Qb)
def ForAllCompleteOrdinaryTowers (R : ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → (Y.Q →* Y.Q) → IntermediateField (Qb p) T.KK → Prop) : Prop :=
  A.P.ForAllCoversWithDerivation fun p _ Y T v D x => ∀ (ζ : ℕ → Qb p) (a b : Fin Y.g → Y.Q) t, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → IsProPSurfaceGroup p a b → T.IsFreeOnPlacesWithGenus Y.g → Gd v D (fx _ T.af ⊤) x → G.HasNoExactRegularForm v D (fx _ T.af ⊤) → IsRetractionOfRank Y.g t → (t.ker : Set Y.Q) = A.P.DistinguishedElements T v →
    R p Y T v D x ζ t (fx _ T.af ⊤)
def HyperellipticLayerLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (a b : Fin Y.g → Y.Q), IsProPSurfaceGroup p a b → T.IsFreeOnPlacesWithGenus Y.g → CentralizerFixesRootsOfUnity T
def HasRamifiedLayersOver {p : ℕ} [Fact p.Prime] {Y : A.P.Su p} (l : Lw Y) (H : Subgroup Y.Q) (I : Set Y.Q) : Prop := (∀ b, SubgroupPairCondition₂ I (H ⊓ B.CharacterLevelSubgroup₂ l.τ b) ⊤) ∧
  ∀ J, J = I ∩ l.τ.ker.map l.U.toSubgroup.subtype → ∀ γ ∈ J, γ ∉ H → ∃ k E, ∃ a ∈ J, B.IsClassKillingSubgroup ⊥ (H ⊓ B.CharacterLevelSubgroup₂ l.τ k) E ∧ a ∈ H.normalCore ∧ E (γ * a * γ⁻¹) ≠ E a
def D0 : Prop := ForAllCompleteOrdinaryTowers fun p _ _ T v D x _ _ L => ∀ W₀ s, IsSpecialFibrePoint₂ p v W₀ → s ∈ ModelLocalRing L x W₀ → IsParameterAt L W₀ s → ∃ W : CurveTowers.T.L.ResidueDisc₂ T.KK, W.W = W₀ ∧ CurveTowers.T.L.IsDiscParameter₂ v D L W s ∧ B.IsUnbranchedOverDisc T ⊥ ⊤ W ∧ HoldsNearBoundary T W s (DistinguishedElements T · ⊆ DistinguishedElements T v) ∧
  ∀ N, IsModelSubfield T N → IsUnramifiedSubfield p v N → x ∈ N → ∀ σ ∈ B.InertialCentralizer T N ∅, σ '' W.A = W.A
section
variable {p : ℕ} [Fact p.Prime] {Y : A.P.Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) (W : CurveTowers.T.L.ResidueDisc₂ T.KK) (s : T.KK) (l : Lw Y) (m : T.KK)
def ClassHasNonvanishingForm : Prop := l.U = ⊤ ∧ l.K = ⊥ ∧ m ∈ fx (Qb p) T.af ⊤ ∧ IsLeadApproximation T v D ζ l.τ m 1 ∧ W.valuation (m / D s) = 1
def ClassWithTowersDerivativeOrder (V : OpenSubgroup Y.Q) (i : ℕ) : Prop := DistinguishedElements T v ⊆ V ∧ ∃ (e₀ : V.toSubgroup →* Multiplicative ℤ_[p]) (m' : _), m' ∈ fx (Qb p) T.af V ∧ IsLeadApproximation T v D ζ e₀ m' 1 ∧ m' / m ∈ W.W ∧ W.valuation (D (m' / m) / (s ^ i * D s)) = 1 ∧
  ∀ d : l.U.toSubgroup, l.τ d = ofAdd 1 → d.1 ∈ V → ∃ e w, l.IsNormCompatibleCuspidalFamily V d e w ∧ ∀ c, (e₀ c).toAdd = e 0 c
end
def ForAllHyperellipticDiscData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → (Y.Q →* Y.Q) → IntermediateField (Qb p) T.KK → CurveTowers.T.L.ResidueDisc₂ T.KK → T.KK → Prop) : Prop :=
  ForAllCompleteOrdinaryTowers fun p _ Y T v D _ ζ t L => ∀ W s, CurveTowers.T.L.IsDiscParameter₂ v D L W s → B.IsUnbranchedOverDisc T ⊥ ⊤ W → R p Y T v D ζ t L W s
def E2 : Prop := ForAllHyperellipticDiscData fun p _ _ T v D ζ _ L W s => ∀ l m V, ClassHasNonvanishingForm T v D ζ W s l m → ClassWithTowersDerivativeOrder T v D ζ W s l m V 0 → ∀ k ≥ 2, ∃ (e : B.CharacterLevelSubgroup₂ l.τ k →* Multiplicative ℤ_[p]) (ξ : _), IsLeadApproximation T v D ζ e ξ (v ξ) ∧ v ξ = ‖ζ k - 1‖ ∧ HasPowerOrderAt T v D L W s ξ k 0
end ProPGrothendieck.CurveTowers.V
