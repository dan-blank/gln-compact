import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Conclusion

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
def MeanOfTwoForms : Prop := ∀ q : ℕ, ∃ c < (1 : ℝ), CurveTowers.F.ForAllDerivationFields fun p _ F _ _ v D L => p = q → ∀ ζ η G y z σ (r : ℝ), IsRadicialStep v D L ζ η G y z σ → v (D G) ^ 20 * ‖ζ - 1‖ ^ 20 ≤ r ^ 20 * p → ∀ f ∈ L⟮y⟯, ∀ n : F, n = ∏ i ∈ Finset.range p, (σ ^ i) f →
  v (D n / n) ≤ r → v (p * D y / y) ≤ r → v ((p * D f / f) ^ p - (p * D y / y) ^ (p - 1) * (D n / n)) ≤ (c * r) ^ p
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
def ClassKillsSubgroup {O : Subgroup Q} (N : Subgroup Q) (e : O →* Multiplicative ℤ_[p]) : Prop := N ≤ O ∧ Continuous e ∧ ∀ d : O, d.1 ∈ N → e d = 1
variable (p) in
def EveryKillingClassIsNorm (N U : Subgroup Q) : Prop := ∀ V ≤ U, ∀ (W : Subgroup V) [W.FiniteIndex] (e : V →* Multiplicative ℤ_[p]), IsOpen (V : Set Q) → IsOpen (W : Set V) → N.subgroupOf V ≤ W → ClassKillsSubgroup N e →
  ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ (∀ d : W, d.1.1 ∈ N → l d = 1) ∧ MonoidHom.transfer l = e
def Kx [IsTopologicalGroup Q] {U : Subgroup Q} {I : Type} (x : I → U) (n : I → ℕ) : Subgroup Q := ((Subgroup.normalClosure (Set.range fun i => x i ^ n i)).map U.subtype).topologicalClosure
variable (T : BranchedGaloisCover (Qb p) Q) {J : Type} (v : J → AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) (r : J → ℝ)
def KillingClassForms (K N U : Subgroup Q) (c : ℝ) : Set T.KK := {ξ | ∃ (O : OpenSubgroup Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]), N ≤ O ∧ O.toSubgroup ≤ U ∧ ClassKillsSubgroup K e ∧ ∀ j, v j ξ ≤ r j ∧ IsLeadApproximation T (v j) D ζ e ξ (c * r j)}
end
def AV (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → Subgroup Y.Q → T.KK → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) D (ζ : ℕ → Qb p) (U : OpenSubgroup Y.Q) s, IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) →
    (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → IsSmoothWithCoordinate v D (fx _ T.af U) s → R p Y T v D ζ U.toSubgroup s
def SL : Prop := CurveTowers.F.ForAllDerivationFields fun p _ F _ _ v D L => ∀ s (ζ : Qb p) G (y : F), IsSmoothWithCoordinate v D L s → IsPrimitiveRoot ζ p → G ∈ L → v G ≤ 1 → y ^ p = 1 + (ζ - 1) ^ p • G → IsSmoothWithCoordinate v D (L⟮y⟯.restrictScalars (Qb p)) s
def SmoothLayersFormModPower : Prop := AV fun p _ Y T v D ζ U s => (∃ I : Subgroup Y.Q, I = DistinguishedElements T v ∧ IsClosed (I : Set Y.Q) ∧ ∀ d ∈ I, ∀ a, v (T.af d a) = v a) ∧ (∀ d ∈ U, ∀ a, D (T.af d a) = T.af d (D a)) ∧
  (∀ O : OpenSubgroup Y.Q, O.toSubgroup ≤ U → (∃ s', IsSmoothWithCoordinate v D (fx _ T.af O) s') ∧ (DistinguishedElements T v ∩ U ⊆ O → IsSmoothWithCoordinate v D (fx _ T.af O) s)) ∧
  ∀ (e : U →* Multiplicative ℤ_[p]) m, Continuous e → (∃ y, Km T ζ e m y) ∧ ∀ r y, Km T ζ e m y → v (p ^ m * D s) < r → IsLeadApproximation T v D ζ e (p ^ m * D y / y) r
def FormDivisionLemma : Prop := AV fun p _ Y T v D ζ U _ => ∀ (e e' : U →* Multiplicative ℤ_[p]) (r r' : ℝ), (∀ ρ > r, IsLeadApproximation T v D ζ e 0 ρ ∧ IsLeadApproximation T v D ζ e' 0 ρ) → 0 < r → r < r' →
  ∀ᶠ j in atTop, ∀ (V : Subgroup Y.Q) s, (∀ d, d ∈ V ↔ ∃ o : U, o = d ∧ (p : ℤ_[p]) ^ j ∣ (e o).toAdd ∧ (p : ℤ_[p]) ^ j ∣ (e' o).toAdd) → IsSmoothWithCoordinate v D (fx _ T.af V) s → ‖ζ 1 - 1‖ * v (p ^ j * D s) ≤ r'
end ProPGrothendieck.CurveTowers.T.K
