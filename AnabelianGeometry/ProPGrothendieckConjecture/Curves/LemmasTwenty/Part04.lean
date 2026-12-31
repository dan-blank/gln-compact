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
def SmallSizesGiveTotalInertia : Prop := AV fun p _ Y T v D _ U s => ∀ N : Subgroup Y.Q, N ≤ U → IsClosed (N : Set Y.Q) → (N.subgroupOf U).Normal → (∀ y ∈ fx (Qb p) T.af N, y ^ p ∈ fx (Qb p) T.af U → v (D y / y) ≤ v (D s) → y ∈ fx (Qb p) T.af U) →
  ∀ u ∈ U, ∃ d ∈ DistinguishedElements T v, d⁻¹ * u ∈ N
def ForAllTowersWithRadii (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (J : Type), (J → AbsoluteValue T.KK ℝ) → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → (J → ℝ) → (_ _ : Subgroup Y.Q) → (J → T.KK) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (J : Type) [Finite J] (v : J → AbsoluteValue T.KK ℝ) D (ζ : ℕ → Qb p) (r : J → ℝ) N (U : OpenSubgroup Y.Q) (s : J → _), (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) →
    N ≤ U → (N.subgroupOf U.toSubgroup).Normal → EveryKillingClassIsNorm p N U.toSubgroup → (∀ j, IsNonarchimedean (v j) ∧ (∀ c : Qb p, v j (algebraMap _ _ c) = ‖c‖) ∧ 0 < r j ∧ IsSmoothWithCoordinate (v j) D (fx _ T.af U) (s j) ∧ ∀ u ∈ U, ∃ d ∈ DistinguishedElements T (v j), d⁻¹ * u ∈ N) →
    R p Y T J v D ζ r N U.toSubgroup s
def FormDivisionLemma : Prop := AV fun p _ Y T v D ζ U _ => ∀ (e e' : U →* Multiplicative ℤ_[p]) (r r' : ℝ), (∀ ρ > r, IsLeadApproximation T v D ζ e 0 ρ ∧ IsLeadApproximation T v D ζ e' 0 ρ) → 0 < r → r < r' →
  ∀ᶠ j in atTop, ∀ (V : Subgroup Y.Q) s, (∀ d, d ∈ V ↔ ∃ o : U, o = d ∧ (p : ℤ_[p]) ^ j ∣ (e o).toAdd ∧ (p : ℤ_[p]) ^ j ∣ (e' o).toAdd) → IsSmoothWithCoordinate v D (fx _ T.af V) s → ‖ζ 1 - 1‖ * v (p ^ j * D s) ≤ r'
def TowerAuxiliaryStatement : Prop := ForAllTowersWithRadii fun _ _ _ T _ v D ζ r N U _ => ∀ K ≤ N, ∀ c > 0, ∀ X, X = KillingClassForms T v D ζ r K N U c → 0 ∈ X ∧ ∀ ξ ∈ X, (∀ μ, (∀ j, v j μ ≤ r j ∧ v j (μ - ξ) < c * r j) → μ ∈ X) ∧ ∀ ξ' ∈ X, ξ - ξ' ∈ X
def G2 : Prop := ∀ (q : ℕ), ∀ c₀ < (1 : ℝ), ∃ c < (1 : ℝ), ForAllTowersWithRadii fun p _ _ T _ v D ζ r N U _ => p = q → ∀ ξ ∈ KillingClassForms T v D ζ r N N U c₀, ∀ ξ' ∈ KillingClassForms T v D ζ r N N U c₀,
  ∃ μ ∈ KillingClassForms T v D ζ r N N U c, ∀ j, v j (μ ^ p - ξ ^ (p - 1) * ξ') ≤ (c * r j) ^ p
def RootsOfClassForms : Prop := ∀ (q a : ℕ), ∀ c₀ < (1 : ℝ), ∃ c < (1 : ℝ), ForAllTowersWithRadii fun p _ _ T _ v D ζ r N U _ => p = q → (∀ j, v j p ≤ c) ∧ ∀ n (ξ : Fin n → Fin (p ^ a) → T.KK), (∀ i k, ξ i k ∈ KillingClassForms T v D ζ r N N U c₀) →
  ∃ μ ∈ KillingClassForms T v D ζ r N N U c, ∀ j, v j (μ ^ p ^ a - ∑ i, ∏ k, ξ i k) ≤ (c * r j) ^ p ^ a
end ProPGrothendieck.CurveTowers.T.K
