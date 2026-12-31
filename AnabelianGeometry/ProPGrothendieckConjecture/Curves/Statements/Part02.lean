import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (W : ValuationSubring T.KK)
def CyclicTowerLevel (k : ℕ) : Subgroup Y.Q := (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap τ
def TowerLevelSet (k : ℕ) : Set Y.Q := AuxiliaryGroupSubset T v ∩ CyclicTowerLevel τ k
def IsNormCompatibleOverForm (T₀ : Y.Q) (m : T.KK) (e : ∀ k, CyclicTowerLevel τ k →* Multiplicative ℤ_[p]) : Prop := IsLeadApproximation T v D ζ (e 0) m 1 ∧ ∀ k, Continuous (e k) ∧ ∀ (d : CyclicTowerLevel τ k) (d' : Fin p → CyclicTowerLevel τ (k + 1)),
  (∀ i, (d' i).1 = (T₀ ^ (i * p ^ k))⁻¹ * d * T₀ ^ (i * p ^ k)) → e k d = ∏ i, e (k + 1) (d' i)
def TowerFunctionCondition (m : T.KK) : Prop := v m = 1 ∧ ∃ y, y ^ p ∈ fx (Qb p) T.af ⊤ ∧ m = p * D y / y
def IsPointOverUnramifiedPoint (z : T.KK → ℂ_[p]) : Prop := IsDiscPoint₂ T x W z ∧ ∀ a ∈ DiscRegularFunctions₂ T x W, (∀ d ∈ AuxiliaryGroupSubset T v, T.af d a = a) → W.valuation a < 1 → ‖z a‖ < 1
def IsLevelParameter (k : ℕ) (u : T.KK) : Prop := k ≠ 0 ∧ Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k u ∧ u ∈ DiscRegularFunctions₂ T x W ∧ u⁻¹ ∈ DiscRegularFunctions₂ T x W ∧ W.valuation (u - 1) < 1
def th (u a : T.KK) : T.KK := u * D a / D u
def DiscPointRelation (z z' : T.KK → ℂ_[p]) : Prop := ∀ a ∈ DiscRegularFunctions₂ T x W, z a = z' a
def KeepsDiscAndPoints (σ : RingAut T.KK) : Prop := σ '' DiscRegularFunctions₂ T x W = DiscRegularFunctions₂ T x W ∧ ∀ z, IsPointOverUnramifiedPoint T v x W z → ∃ z', IsPointOverUnramifiedPoint T v x W z' ∧ MovesPointTo₂ T x W σ z z'
def IsArtinSchreierCovering (j : ℕ) (u : T.KK) (ε : Y.Q → ℕ) (y : T.KK) (g a : ℕ → Qb p) (c : Qb p) : Prop := y ∈ DiscRegularFunctions₂ T x W ∧ (∀ d ∈ TowerLevelSet T v τ j, T.af d y = ζ 1 ^ ε d • y) ∧ 1 < ‖c‖ ∧ (∀ n, ‖a n‖ ≤ ‖c‖ ∧ ‖g n‖ ≤ 1) ∧ ‖g 0‖ = 1 ∧
  FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range g ∪ Set.range a)) ∧ ∀ z (A : ℂ_[p]), IsPointOverUnramifiedPoint T v x W z → z y = (∑' n, g n * (z u - 1) ^ n) * (1 + (ζ 1 - 1) * A) → ‖A ^ p - A - ∑' n, a n * (z u - 1) ^ n‖ < 1
def LocalFieldPairCondition (K₁ K : IntermediateField ℚ_[p] (Qb p)) (e n : ℕ) (ϖ : Qb p) : Prop := K₁ ≤ K ∧ Ba K (e * p ^ n) ϖ ∧ ϖ ^ p ^ n ∈ K₁ ∧ ∀ a ∈ K₁, (a ≠ 0 → ∃ m : ℤ, HasValuationEq a (m / e)) ∧ ∃ a' ∈ K, ‖a' ^ p ^ n - a‖ ≤ ‖a‖ / p
end
def ForAllTowersWithCharacter (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → (Y.Q →* Multiplicative ℤ_[p]) → Y.Q → T.KK → Prop) : Prop :=
  ForAllDiscData fun p _ Y T v D x ζ _ => ∀ (τ : Y.Q →* Multiplicative ℤ_[p]) T₀ m, IsTowerFrame T v D x ⊤ → TowerFunctionCondition T v D m → IsLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) m 1 → T₀ ∈ AuxiliaryGroupSubset T v → τ T₀ = ofAdd 1 → R p Y T v D x ζ τ T₀ m
def ForAllCyclicDiscData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → (Y.Q →* Multiplicative ℤ_[p]) → Y.Q → T.KK → ValuationSubring T.KK → T.KK → Prop) : Prop :=
  ForAllTowersWithCharacter fun p _ Y T v D x ζ τ T₀ m => ∀ W s, O.DiscAuxiliaryCondition T v x W s → W.valuation (m / D s) = 1 → R p Y T v D x ζ τ T₀ m W s
def C2 : Prop := ForAllTowersWithCharacter fun p _ _ T v D _ ζ τ T₀ m => ∀ (u : ℕ → T.KK) b, b ≠ 0 → (∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (u k) ∧ v (u k) = 1) → (∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel τ b), v (th T D (u b) a) ≤ v a ∧ ∀ i < b,
    v (T.af (T₀ ^ p ^ i) a - a - (ζ (b - i) - 1) • th T D (u b) a) ≤ ‖ζ (b - i) - 1‖ ^ 2 * v a) ∧ ∀ m' e (φ : ℕ → T.KK) n, TowerFunctionCondition T v D m' → IsNormCompatibleOverForm T v D ζ τ T₀ m' e →
  (∀ k ≠ 0, φ k ∈ fx (Qb p) T.af (CyclicTowerLevel τ k) ∧ IsLeadApproximation T v D ζ (e k) (φ k * D (u k) / u k) 1) → v ((th T D (u b))^[n] (φ b) ^ p ^ b - (fun a => D a / m)^[n] (m' / m)) < 1 ∧
    ∀ j ≤ b, j ≠ 0 → v ((th T D (u b))^[n] (φ b) ^ p ^ (b - j) - (th T D (u j))^[n] (φ j)) ≤ ‖ζ 1 - 1‖
def C3 : Prop := ForAllCyclicDiscData fun p _ _ T v D x ζ τ _ _ W s => (∀ z, IsDiscPoint₂ T x W z → (∃ d, IsPointOverUnramifiedPoint T v x W (z ∘ T.af d)) ∧ (IsPointOverUnramifiedPoint T v x W z → ∀ d, IsPointOverUnramifiedPoint T v x W (z ∘ T.af d) ↔ d ∈ AuxiliaryGroupSubset T v)) ∧ ∀ k ≠ 0, (∃ u, IsLevelParameter T x ζ τ W k u) ∧ ∀ u, IsLevelParameter T x ζ τ W k u →
  v u = 1 ∧ D s / D u ∈ DiscRegularFunctions₂ T x W ∧ v (p ^ k * D u) = 1 ∧ (∀ c : ℂ_[p], ‖c - 1‖ < 1 ↔ ∃ z, IsPointOverUnramifiedPoint T v x W z ∧ z u = c) ∧ (∀ z z', IsPointOverUnramifiedPoint T v x W z → IsPointOverUnramifiedPoint T v x W z' → ‖z s - z' s‖ = ‖z u ^ p ^ k - z' u ^ p ^ k‖ ∧
    (z u = z' u → ∃ d ∈ TowerLevelSet T v τ k, DiscPointRelation T x W z' (z ∘ T.af d))) ∧ ∀ a ∈ DiscRegularFunctions₂ T x W, (∀ d ∈ TowerLevelSet T v τ k, T.af d a = a) → ∃ c : ℕ → Qb p, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range c)) ∧ IsGreatest (Set.range fun n => ‖c n‖) (v a) ∧
      (v a ≤ 1 → W.valuation (a - algebraMap _ _ (c 0)) < 1) ∧ ∀ z, IsPointOverUnramifiedPoint T v x W z → HasSum (fun n => c n * (z u - 1) ^ n) (z a) ∧ HasSum (fun n => (n + 1 : ℕ) * c (n + 1) * (z u - 1) ^ n) (z (D a / D u))
def CentreFreeModInertia : Prop := G.ForAllValuedTowersWithCoordinate fun _ _ _ T v D x => IsTowerFrame T v D x ⊤ → ∀ f, (∀ q, f * q * f⁻¹ * q⁻¹ ∈ AuxiliaryGroupSubset T v) → f ∈ AuxiliaryGroupSubset T v
def C4 : Prop := ForAllDiscData fun p _ _ T v D x _ _ => ∀ N (B : Finset T.KK) (S : Finset (ValuationSubring T.KK)) (K₀ : IntermediateField ℚ_[p] (Qb p)), M.IsNormalFormOfCurve T N → IsTowerFrame T v D x ⊤ → (∀ W ∈ S, IsSpecialFibrePoint₂ p v W) → FiniteDimensional ℚ_[p] K₀ →
  ∃ K₁ ≥ K₀, ∃ e, ∀ n, ∃ (K : IntermediateField ℚ_[p] (Qb p)) (ϖ : _) (Z : Subgroup (RingAut T.KK)) (r : Z →* (Qb p ≃ₐ[K] Qb p)), LocalFieldPairCondition K₁ K e n ϖ ∧ GaloisSubgroupCondition K r.range ∧ ∀ σ : Z, σ.1 ∈ TowerAutomorphismsOver T v N ∧ TowerAutomorphismCondition T v σ ∧ (∀ a ∈ B, σ.1 a = a) ∧
    (∀ W ∈ S, KeepsDiscAndPoints T v x W σ) ∧ ∀ c, σ.1 (algebraMap _ _ c) = algebraMap _ _ (r σ c)
def C7 : Prop := ForAllCyclicDiscData fun p _ Y T v _ x ζ τ _ _ W _ => ∀ (P : OpenNormalSubgroup Y.Q) k j u (ε : Y.Q → ℕ), k + 3 ≤ j → IsLevelParameter T x ζ τ W j u → (∀ a ∈ TowerLevelSet T v τ k, (a ∈ P → p ∣ ε a) ∧ ∀ b ∈ TowerLevelSet T v τ k, ε (a * b) ≡ ε a + ε b [MOD p]) →
  (∃ a ∈ AuxiliaryGroupSubset T v, τ a = 1 ∧ ¬ p ∣ ε a) → ∃ y g a n, IsArtinSchreierCovering T v x ζ τ W j u ε y g a (a n) ∧ ¬ p ∣ n ∧ ‖a n‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j)
def X1 : Prop := ForAllPolynomialConfigurations fun p _ K _ _ Z _ _ _ _ _ _ R m => ∀ S₁ Ψ₁ R₁, m S₁ Ψ₁ R₁ → (∀ σ : Qb p ≃ₐ[K] Qb p, (∀ w ∈ R, σ w = w) → ∀ z ∈ R₁, (σ ^ p) z = z) ∧ ∀ w ∈ R, ∀ z ∈ R₁, (∀ σ ∈ Z, σ w = w ↔ σ z = z) → K⟮z⟯ = K⟮w⟯
end ProPGrothendieck.CurveTowers.C
