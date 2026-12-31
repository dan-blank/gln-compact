import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
structure CharPTower (p : ℕ) where
  (k E F : Type)
  [k1 : Field k] [k2 : CharP k p] [k3 : IsAlgClosed k] [e1 : Field E] [e2 : Algebra k E] [f1 : Group F] [f2 : TopologicalSpace F] [f3 : MeasureValuedCocycles.Pf F] [a1 : MulSemiringAction F E] [a2 : SMulCommClass F k E]
  d : Derivation k E E
  x : E
attribute [instance] CharPTower.k1 CharPTower.k2 CharPTower.k3 CharPTower.e1 CharPTower.e2 CharPTower.f1 CharPTower.f2 CharPTower.f3 CharPTower.a1 CharPTower.a2
namespace CharPTower
variable {p : ℕ} (X : CharPTower p) (V : Subgroup X.F)
def IsFixedBySubgroup₆ (a : X.E) : Prop := ∀ γ ∈ V, γ • a = a
def IsParameterAtPlace (W : ValuationSubring X.E) (s : X.E) : Prop := IsPlaceTrivialOnConstants X.k W ∧ X.IsFixedBySubgroup₆ ⊤ s ∧ W.valuation s < 1 ∧ ∀ a, W.valuation a < 1 → W.valuation a ≤ W.valuation s
def HasValueAtPlace₈ (W : ValuationSubring X.E) (a : X.E) (c : X.k) : Prop := W.valuation (a - algebraMap _ _ c) < 1
def M : Set X.E := {m | (∃ f, X.IsFixedBySubgroup₆ V f ∧ m = X.d f / f) ∧ ∀ W s, X.IsParameterAtPlace W s → m / X.d s ∈ W}
def B (y : X.E) : Set X.E := {a | X.IsFixedBySubgroup₆ V a ∧ IsIntegral (Algebra.adjoin X.k {y}) a}
def IsUnramifiedOrdinary : Prop := (∀ c : X.k, ∃ n ≠ 0, c ^ p ^ n = c) ∧ (∀ U : OpenSubgroup X.F, ∃ e, U.toSubgroup.index = p ^ e) ∧ (∀ a : X.E, IsOpen {γ : X.F | γ • a = a}) ∧ X.IsFixedBySubgroup₆ ⊤ X.x ∧ X.d X.x = 1 ∧ (∀ (γ : X.F) a, X.d (γ • a) = γ • X.d a) ∧
  (∃ L : IntermediateField X.k⟮X.x⟯ X.E, FiniteDimensional X.k⟮X.x⟯ L ∧ ∀ a, a ∈ L ↔ X.IsFixedBySubgroup₆ ⊤ a) ∧ (∀ (W : ValuationSubring X.E) (γ : X.F), IsPlaceTrivialOnConstants X.k W → γ • W = W → γ = 1) ∧ ∀ U : OpenSubgroup X.F, ∃ n, 2 ≤ n ∧
    Nat.card {l : U.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ n ∧ (∃ m : Fin n → X.E, (∀ i, m i ∈ X.M U) ∧ LinearIndependent X.k m) ∧
    ∀ (a : Fin (n + 1) → X.E) (j : ℕ), (∀ i, X.x ^ j * a i ∈ X.B U X.x) → ∃ c : Fin (n + 1) → X.k, c ≠ 0 ∧ ∑ i, c i • a i ∈ X.B U X.x + X.B U X.x⁻¹
def HasPolarPartOnOrbit (W : ValuationSubring X.E) (s φ : X.E) (c : X.F → X.k) : Prop := (∀ W', IsPlaceTrivialOnConstants X.k W' → ((∃ γ ∈ V, W' = γ • W) → φ - s ∈ W') ∧ ((∀ γ ∈ V, W' ≠ γ • W) → φ ∈ W')) ∧ ∀ γ ∈ V, γ • φ = φ + algebraMap _ _ (c γ)
def FormsDualToClasses (μ : X.F → X.E) : Prop := μ '' V = X.M V ∧ ∀ W s, X.IsParameterAtPlace W s → ∀ γ ∈ V, ∃ f : PowerSeries X.k, (∀ N, (μ γ / X.d s - Polynomial.aeval s (trunc N f)) / s ^ N ∈ W) ∧ ∀ n φ c, X.HasPolarPartOnOrbit V W (s⁻¹ ^ (n + 1)) φ c → c γ = coeff n f
end CharPTower
def ForAllCurvesWithLayer (T : ∀ (p : ℕ) (X : CharPTower p), OpenSubgroup X.F → Prop) : Prop := ∀ (p : ℕ) (X : CharPTower p) V, p.Prime → X.IsUnramifiedOrdinary → T p X V
def P1 : Prop := ForAllCurvesWithLayer fun _ X V => (∀ W, IsPlaceTrivialOnConstants X.k W → (∃ s, X.IsParameterAtPlace W s) ∧ (∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) ∧ ∀ a b, b ≠ 0 → ∃ a', X.IsFixedBySubgroup₆ ⊤ a' ∧ (a - a') / b ∈ W) ∧ (∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c) ∧ ∀ (a : ValuationSubring X.E → X.E) (S : Finset (ValuationSubring X.E)),
  (∀ W, X.IsFixedBySubgroup₆ V (a W) ∧ (∀ γ ∈ V, a (γ • W) = a W) ∧ (a W ∈ W ∨ ∃ γ ∈ V, γ • W ∈ S)) → ∃ φ, ∀ W, IsPlaceTrivialOnConstants X.k W → φ - a W ∈ W
def P2 : Prop := ForAllCurvesWithLayer fun _ X V => (∃ μ, X.FormsDualToClasses V μ) ∧ (X.M V).Finite ∧ ∀ W s, X.IsParameterAtPlace W s → ∃ m ∈ X.M V, W.valuation (m / X.d s) = 1
def S1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (R B k : Type) [CommRing R] [CommRing B] [Algebra (ZMod p) R] [Algebra.FiniteType (ZMod p) R] [Algebra R B] [Field k] [CharP k p] [IsAlgClosed k] (s : B), IsIntegral R s → Algebra.adjoin R {s} = ⊤ →
  (∀ f g : B →+* k, f.comp (algebraMap R B) = g.comp (algebraMap R B) → f s = g s) → ∃ a r, s ^ p ^ a = algebraMap R B r
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK)
def PreservesLogFormRelations (O : Subgroup Y.Q) (σ : Qb p ≃ₐ[ℚ_[p]] Qb p) : Prop := ∀ n (y : Fin n → T.KK) (P : MvPolynomial (Fin n) (Qb p)) e m, (∀ i, y i ^ p ∈ fx (Qb p) T.af O) → m = (fun i => p * D (y i) / y i) → P.IsHomogeneous e → (∀ j, ‖P.coeff j‖ ≤ 1) →
  v (MvPolynomial.aeval m P) < 1 → v (MvPolynomial.aeval m (P.map σ.toRingEquiv.toRingHom)) < 1
def K0 (c : Qb p) : Prop := ‖c‖ ≤ 1 ∧ ∃ O : OpenSubgroup Y.Q, AuxiliaryGroupSubset T v ⊆ O ∧ ∀ σ, PreservesLogFormRelations T v D O σ → ‖σ c - c‖ < 1
end
def P0 : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => IsTowerFrame T v D x ⊤ → ∃ (X : CharPTower p) (A : Subring T.KK) (r : A →+* X.E) (ρ : Y.Q →* X.F), X.IsUnramifiedOrdinary ∧ (∀ a, a ∈ A ↔ v a ≤ 1 ∧ ∀ d ∈ AuxiliaryGroupSubset T v, T.af d a = a) ∧ (∀ a, r a = 0 ↔ v a < 1) ∧ Continuous ρ ∧
  Function.Surjective ρ ∧ (ρ.ker : Set Y.Q) = AuxiliaryGroupSubset T v ∧ (∀ d (a a' : A), a' = T.af d a → r a' = ρ d • r a) ∧ (∀ b, (∃ c, b = algebraMap X.k _ c) ↔ ∃ (a : A) (c : Qb p), a.1 = algebraMap _ _ c ∧ r a = b) ∧
  ∀ (U : OpenSubgroup X.F) m, m ∈ X.M U ↔ ∃ (a : A) (y : T.KK), y ^ p ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ) ∧ a = p * D y / y ∧ r a = m
end ProPGrothendieck.CurveTowers.S
