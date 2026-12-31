import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
def cu (i : Fin (r + 1)) (q : Y.Q) : Y.Q := q * S.c i (ofAdd 1) * q⁻¹
def CuspidalMarkPowerSubgroup (a : ℕ) : Subgroup Y.Q := (Subgroup.normalClosure (Set.range fun i : Fin r => S.c i.succ (ofAdd 1) ^ p ^ a)).topologicalClosure
def RetractsOnUnramifiedPart (t : Y.Q →* Y.Q) : Prop := 2 ≤ γ ∧ IsRetractionOfRank γ t ∧ (∀ i q, t (cu S i q) = 1) ∧ Nat.card {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker} = p ^ γ
def SubgroupPairCondition₂ (I : Set Y.Q) (H U : Subgroup Y.Q) : Prop := ∀ u ∈ U, ∃ d ∈ I, u * d⁻¹ ∈ H
def Fr (K : Subgroup Y.Q) (H : OpenSubgroup Y.Q) (U : Subgroup Y.Q) : Prop := ∃ (N : Subgroup Y.Q) (H' : OpenSubgroup Y.Q), K ≤ N ∧ N ≤ H' ∧ H' ≤ H ∧ EveryKillingClassIsNorm p N H ∧ (∀ e : H.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup K e → ClassKillsSubgroup N e) ∧
  ∀ I : Subgroup Y.Q, IsClosed (I : Set Y.Q) → SubgroupPairCondition₂ I H'.toSubgroup U → ∀ O : OpenSubgroup Y.Q, N ≤ O → O ≤ H → SubgroupPairCondition₂ I O.toSubgroup U
def LeadsOfSize (N : Subgroup Y.Q) (ρ : ℝ) : Set T.KK := KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) N N ⊤ 1
def HasLogFormClassOfLayer (U : OpenSubgroup Y.Q) (m : T.KK) (R : Fin (r + 1) → Y.Q → Prop) : Prop := DistinguishedElements T v ⊆ U ∧ ∃ l : U.toSubgroup →* Multiplicative ℤ_[p], (∃ y, Km T ζ l 1 y ∧ m = p * D y / y) ∧ IsLeadApproximation T v D ζ l m 1 ∧
  ∀ i q (d : U.toSubgroup), d = cu S i q → (R i q → IsUnit (l d).toAdd) ∧ (¬ R i q → l d = 1)
variable (L : IntermediateField (Qb p) T.KK) (W : CurveTowers.T.L.ResidueDisc₂ T.KK) (s : T.KK)
def HasPowerOrderAt (ξ : T.KK) (C : ℕ) (n : ℤ) : Prop := ∃ κ : Qb p, ∃ h ∈ L, W.valuation (h - 1) < 1 ∧ v (ξ ^ p ^ C - κ • (h * s ^ n * D s ^ p ^ C)) < ‖κ‖
def LiesOverCircle (ρ : ℝ) (w : AbsoluteValue T.KK ℝ) : Prop := IsNonarchimedean w ∧ (∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖ ∧ w (s - algebraMap _ _ c) = max ρ ‖c‖) ∧ ∀ a ∈ W.A, w a ≤ 1
def HoldsNearBoundary (R : AbsoluteValue T.KK ℝ → Prop) : Prop := ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ (ϖ : Qb p) w, ‖ϖ‖ = ρ → LiesOverCircle T W s ρ w → R w
end
def ForAllSurfaceGroupEndomorphisms (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (γ r : ℕ), CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q → (Y.Q →* Y.Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) γ r S t, RetractsOnUnramifiedPart S t → R p Y γ r S t
def ClassesWithTwoPoles₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) γ r (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) (U : OpenSubgroup Y.Q), γ ≠ 0 → (∀ a, EveryKillingClassIsNorm p (CuspidalMarkPowerSubgroup S a) ⊤) ∧ ((∀ i q, cu S i q ∈ U) → (∀ l : U.toSubgroup →* Multiplicative (ZMod p), Continuous l →
  ∃ e : U.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ ∀ d, PadicInt.toZMod (e d).toAdd = (l d).toAdd ∧ (l d = 1 → ∀ i q, d = cu S i q → e d = 1)) ∧ ∀ i q j o, ¬ (i = j ∧ q * o⁻¹ ∈ U) → U.toSubgroup.Normal →
    ∃ e : U.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ ∀ k s (d : U.toSubgroup), d = cu S k s → (k = i ∧ s * q⁻¹ ∈ U → e d = ofAdd 1) ∧ (¬ (k = i ∧ s * q⁻¹ ∈ U) → ¬ (k = j ∧ s * o⁻¹ ∈ U) → e d = 1))
def ForAllRetractedTowers (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → ∀ γ r, CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q → (Fin (r + 1) → ValuationSubring T.KK) → (Y.Q →* Y.Q) → Prop) : Prop :=
  ForAllCuspidalTowers fun p _ Y T v D x ζ γ r S V => ∀ t, RetractsOnUnramifiedPart S t → (t.ker : Set Y.Q) = DistinguishedElements T v → R p Y T v D x ζ γ r S V t
def D0 : Prop := ForAllRetractedTowers fun p _ Y T v D x ζ _ _ S V t => ∀ L, L = fx (Qb p) T.af ⊤ → ∃ W s, CurveTowers.T.L.IsDiscParameter₂ v D L W s ∧ (∀ V', CurveTowers.T.L.PlaceLiesInLocalDisc p W V' ↔ PlaceLiesInResidueDisc L x W.W V') ∧ PlaceLiesInResidueDisc L x W.W (V 0) ∧ (∀ N, IsModelSubfield T N → x ∈ N → ∀ σ ∈ B.InertialCentralizer T N ∅, σ '' W.A = W.A) ∧
  (∃ (τ : (⊤ : Subgroup Y.Q) →* _) (m : _), ClassKillsSubgroup t.range τ ∧ (∀ i q (d : (⊤ : Subgroup Y.Q)), d = cu S i q → τ d = 1) ∧ IsLeadApproximation T v D ζ τ m 1 ∧ v m = 1 ∧ HasPowerOrderAt T v D L W s m 0 0) ∧ HoldsNearBoundary T W s (DistinguishedElements T · ⊆ DistinguishedElements T v) ∧
  ∃ u, ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → HoldsNearBoundary T W s fun w => ∀ e : U.toSubgroup →* Multiplicative ℤ_[p], Continuous e → (∀ q (d : U.toSubgroup), d = cu S 0 q → (p : ℤ_[p]) ∣ (e d).toAdd - u) → IsLeadApproximation T w D ζ e (D s / s) (w (D s / s))
def ForAllCuspidalDiscData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → Subgroup Y.Q → IntermediateField (Qb p) T.KK → CurveTowers.T.L.ResidueDisc₂ T.KK → T.KK → Prop) : Prop :=
  K.AV fun p _ Y T v D ζ U s => ∀ W, CurveTowers.T.L.IsDiscParameter₂ v D (fx _ T.af U) W s → (∀ d ∈ U, ∀ a, v (T.af d a) = v a) → R p Y T v D ζ U (fx _ T.af U) W s
def PassageToBoundary : Prop := ForAllCuspidalDiscData fun p _ Y T v D ζ U L W s => (∀ a, (∀ ρ > v a, HoldsNearBoundary T W s (· a < ρ)) ∧ (a ∈ L → W.valuation a < 1 → HoldsNearBoundary T W s (· a < 1))) ∧ ∀ O : OpenSubgroup Y.Q, O.toSubgroup ≤ U →
  (SubgroupPairCondition₂ (DistinguishedElements T v) O U → ∀ s', IsSmoothWithCoordinate v D (fx _ T.af O) s' → ∀ ρ > v (D s'), HoldsNearBoundary T W s fun w => SubgroupPairCondition₂ (DistinguishedElements T w) O U ∧ ∃ s'', IsSmoothWithCoordinate w D (fx _ T.af O) s'' ∧ w (D s'') < ρ) ∧ ∀ (e : O.toSubgroup →* Multiplicative ℤ_[p]) ξ ρ, IsLeadApproximation T v D ζ e ξ ρ → ∃ ρ' < ρ, HoldsNearBoundary T W s (IsLeadApproximation T · D ζ e ξ ρ')
end ProPGrothendieck.CurveTowers.W
