import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (W : ValuationSubring T.KK)
def CyclicTowerLevel (k : ℕ) : Subgroup Y.Q := (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap τ
def TowerFunctionCondition (m : T.KK) : Prop := v m = 1 ∧ ∃ y, y ^ p ∈ fx (Qb p) T.af ⊤ ∧ m = p * D y / y
def IsPointOverUnramifiedPoint (z : T.KK → ℂ_[p]) : Prop := IsDiscPoint₂ T x W z ∧ ∀ a ∈ DiscRegularFunctions₂ T x W, (∀ d ∈ AuxiliaryGroupSubset T v, T.af d a = a) → W.valuation a < 1 → ‖z a‖ < 1
def KeepsDiscAndPoints (σ : RingAut T.KK) : Prop := σ '' DiscRegularFunctions₂ T x W = DiscRegularFunctions₂ T x W ∧ ∀ z, IsPointOverUnramifiedPoint T v x W z → ∃ z', IsPointOverUnramifiedPoint T v x W z' ∧ MovesPointTo₂ T x W σ z z'
def LocalFieldPairCondition (K₁ K : IntermediateField ℚ_[p] (Qb p)) (e n : ℕ) (ϖ : Qb p) : Prop := K₁ ≤ K ∧ Ba K (e * p ^ n) ϖ ∧ ϖ ^ p ^ n ∈ K₁ ∧ ∀ a ∈ K₁, (a ≠ 0 → ∃ m : ℤ, HasValuationEq a (m / e)) ∧ ∃ a' ∈ K, ‖a' ^ p ^ n - a‖ ≤ ‖a‖ / p
end
def C4 : Prop := ForAllDiscData fun p _ _ T v D x _ _ => ∀ N (B : Finset T.KK) (S : Finset (ValuationSubring T.KK)) (K₀ : IntermediateField ℚ_[p] (Qb p)), M.IsNormalFormOfCurve T N → IsTowerFrame T v D x ⊤ → (∀ W ∈ S, IsSpecialFibrePoint₂ p v W) → FiniteDimensional ℚ_[p] K₀ →
  ∃ K₁ ≥ K₀, ∃ e, ∀ n, ∃ (K : IntermediateField ℚ_[p] (Qb p)) (ϖ : _) (Z : Subgroup (RingAut T.KK)) (r : Z →* (Qb p ≃ₐ[K] Qb p)), LocalFieldPairCondition K₁ K e n ϖ ∧ GaloisSubgroupCondition K r.range ∧ ∀ σ : Z, σ.1 ∈ TowerAutomorphismsOver T v N ∧ TowerAutomorphismCondition T v σ ∧ (∀ a ∈ B, σ.1 a = a) ∧
    (∀ W ∈ S, KeepsDiscAndPoints T v x W σ) ∧ ∀ c, σ.1 (algebraMap _ _ c) = algebraMap _ _ (r σ c)
def X1 : Prop := ForAllPolynomialConfigurations fun p _ K _ _ Z _ _ _ _ _ _ R m => ∀ S₁ Ψ₁ R₁, m S₁ Ψ₁ R₁ → (∀ σ : Qb p ≃ₐ[K] Qb p, (∀ w ∈ R, σ w = w) → ∀ z ∈ R₁, (σ ^ p) z = z) ∧ ∀ w ∈ R, ∀ z ∈ R₁, (∀ σ ∈ Z, σ w = w ↔ σ z = z) → K⟮z⟯ = K⟮w⟯
end ProPGrothendieck.CurveTowers.C
