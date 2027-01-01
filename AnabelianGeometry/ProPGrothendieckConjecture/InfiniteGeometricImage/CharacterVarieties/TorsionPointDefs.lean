import AnabelianGeometry.ProPGrothendieckConjecture.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.MeasureStatements

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open Module AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MultivariableSenOperator.Stmt
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (ι : ℂ_[p] →+* ℂ) (ev : padicIntMvPowerSeries p h →+* ℂ_[p]) (B : Submodule ℤ_[p] (Fin h → ℤ_[p]))
def IsPointOfLevel (n : ℕ) : Prop := Continuous ev ∧ ∀ a, ev (th p a) ^ p ^ n = 1
def Tq : Prop := ∃ n, IsPointOfLevel ev n
def IsTorsionPointOnFlat (ev' : padicIntMvPowerSeries p h →+* ℂ_[p]) : Prop := Tq ev' ∧ ∀ b ∈ B, ev' (th p b) = ev (th p b)
def IsPSaturated : Prop := ∀ a, (p : ℤ_[p]) • a ∈ B → a ∈ B
variable (p h) in
abbrev DerivationFamily : Type := Dual ℤ_[p] (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] Derivation ℤ_[p] (padicIntMvPowerSeries p h) (padicIntMvPowerSeries p h)
variable (D : DerivationFamily p h)
def IsInvariantDerivation : Prop := ∀ x, Continuous (D x) ∧ ∀ a, D x (th p a) = x a • th p a
def jt (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) (F : padicIntMvPowerSeries p h →₀ ℂ_[p]) : ℂ_[p] := F.sum fun f c => c * ev (l.foldr (D ·) f)
variable (e : (padicIntMvPowerSeries p h →+* ℂ_[p]) → ℂ_[p])
def IsScaledInterpolable : Prop := ∃ c : ℕ, ∀ n : ℕ, ∃ f, ∀ ev, IsPointOfLevel ev n → ev f = p ^ (n + c) * e ev
variable (g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (σ : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h) (Q : ℚ)
end
def ForallPrimesAndRanks (T : ∀ (p : ℕ) [Fact p.Prime], ℕ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] h, T p h
def IwasawaAlgebraBasics : Prop := ForallPrimesAndRanks fun p _ h => Continuous (th p (h := h)) ∧ (∀ P : Submodule ℤ_[p] (padicIntMvPowerSeries p h), IsClosed (P : Set (padicIntMvPowerSeries p h)) → (∀ a, th p a ∈ P) → P = ⊤) ∧ (∀ f : padicIntMvPowerSeries p h, (∀ ev, Tq ev → ev f = 0) → f = 0) ∧
  (∀ h' (L : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] Fin h' → ℤ_[p]), ∃ π : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h', Continuous π ∧ ∀ a, π (th p a) = th p (L a)) ∧ (∀ (ev : padicIntMvPowerSeries p h →+* ℂ_[p]) (c : ℤ_[p]) f, Continuous ev → ev (c • f) = zC p c * ev f ∧ ‖ev f‖ ≤ 1) ∧ ∀ n : ℕ,
  (∀ ψ : Multiplicative (Fin h → ℤ_[p]) →* ℂ_[p], ψ ^ p ^ n = 1 → ∃! ev, IsPointOfLevel ev n ∧ ∀ a, ev (th p a) = ψ (.ofAdd a)) ∧ (∀ f, ∃! a : (Fin h → ZMod (p ^ n)) → ℤ_[p], ∀ ev, IsPointOfLevel ev n → ev f = ∑ᶠ y, zC p (a y) * ev (th p fun i => (y i).val)) ∧
  ∀ a : (Fin h → ZMod (p ^ n)) → ℂ_[p], (∀ ev, IsPointOfLevel ev n → ∑ᶠ y, a y * ev (th p fun i => (y i).val) = 0) → a = 0
def JetsDetectFlat : Prop := ForallPrimesAndRanks fun p _ h => (∃ D : DerivationFamily p h, IsInvariantDerivation D) ∧ ∀ (D : DerivationFamily p h) B ev, IsInvariantDerivation D → IsPSaturated B → Tq ev → (∀ S : Finset _, (∀ a ∈ S, a ∉ B) → ∃ ev', IsTorsionPointOnFlat ev B ev' ∧ ∀ a ∈ S, ev' (th p a) ≠ 1) ∧ ∀ F,
  ((∀ l, (∀ x ∈ l, B ≤ LinearMap.ker x) → jt ev D l F = 0) ↔ ∀ ev', IsTorsionPointOnFlat ev B ev' → jt ev' D [] F = 0) ∧ ((∃ ev', IsTorsionPointOnFlat ev B ev' ∧ jt ev' D [] F ≠ 0) → ∃ S : Finset _, (∀ a ∈ S, a ∉ B) ∧ ∀ ev', IsTorsionPointOnFlat ev B ev' → (∀ a ∈ S, ev' (th p a) ≠ 1) → jt ev' D [] F ≠ 0)
def WallEquation : Prop := ForallPrimesAndRanks fun p _ h => ∀ (ev : padicIntMvPowerSeries p h →+* ℂ_[p]) a, Tq ev → IsPSaturated (ℤ_[p] ∙ a) → a ≠ 0 → ∃ P, ¬ IsUnit P ∧ ∀ f, (∀ ev', IsTorsionPointOnFlat ev (ℤ_[p] ∙ a) ev' → ev' f = 0) → P ∣ f
end ProPGrothendieck.CharacterVariety
