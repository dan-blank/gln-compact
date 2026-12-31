import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.M AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (W : ValuationSubring T.KK) (s : T.KK)
def DiscRegularFunctions₂ : Set T.KK := {a | ∃ c : Qb p, c ≠ 0 ∧ IsIntegral (Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W)) (c • a)}
def IsDiscPoint₂ (z : T.KK → ℂ_[p]) : Prop := (∀ c : Qb p, z (algebraMap _ _ c) = c) ∧ (∀ a ∈ DiscRegularFunctions₂ T x W, ∀ b ∈ DiscRegularFunctions₂ T x W, z (a + b) = z a + z b ∧ z (a * b) = z a * z b) ∧ ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, W.valuation a < 1 → ‖z a‖ < 1
def DiscAuxiliaryCondition : Prop := IsSpecialFibrePoint₂ p v W ∧ s ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ∧ IsParameterAt (fx (Qb p) T.af ⊤) W s
variable {O : Subgroup Y.Q} (l : O →* Multiplicative ℤ_[p])
def MovesPointTo₂ (σ : RingAut T.KK) (z z' : T.KK → ℂ_[p]) : Prop := ∃ g : padicAbsGaloisGroup p, (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) ∧ ∀ a ∈ DiscRegularFunctions₂ T x W, z' (σ a) = g • z a
def TowerAutomorphismsOver (N : Subfield T.KK) : Set (RingAut T.KK) := {τ | (∀ a ∈ N, τ a = a) ∧ (∀ q, Commute τ (T.af q)) ∧ ∀ a, v (τ a) = v a}
def TowerAutomorphismCondition (σ : RingAut T.KK) : Prop := ∀ c : Qb p, ‖c‖ ≤ 1 → v (σ (algebraMap _ _ c) - algebraMap _ _ c) < 1
end
def ForAllDiscData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → Subgroup Y.Q → Prop) : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => ∀ (ζ : ℕ → Qb p) (O : OpenSubgroup Y.Q),
  Gd v D (fx _ T.af ⊤) x → (∀ d a, v (T.af d a) = v a) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → R p Y T v D x ζ O.toSubgroup
end ProPGrothendieck.CurveTowers.O
