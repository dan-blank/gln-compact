import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements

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
def IsWeightFunctionSpace {S : Type} (τ : S → S) (a : ℝ) (V : Submodule ℂ_[p] (S → ℂ_[p])) : Prop := FiniteDimensional ℂ_[p] V ∧ (∀ f ∈ V, f ∘ τ ∈ V) ∧ ∀ f ∈ V, ∀ α, f ≠ 0 → f ∘ τ = α • f → ‖ι α‖ ^ 2 = a
variable (g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (σ : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h) (Q : ℚ)
def IsPureInducedAutomorphism : Prop := Continuous σ ∧ (∀ a, σ (th p a) = th p (g a)) ∧ (∀ a i, (p : ℤ_[p]) ∣ g a i - a i) ∧ 1 < Q ∧ ∀ α, (g.toLinearMap.charpoly.map (zC p)).IsRoot α → ‖ι α‖ ^ 2 = Q
end
def ForallPrimesAndRanks (T : ∀ (p : ℕ) [Fact p.Prime], ℕ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] h, T p h
def IwasawaAlgebraBasics : Prop := ForallPrimesAndRanks fun p _ h => Continuous (th p (h := h)) ∧ (∀ P : Submodule ℤ_[p] (padicIntMvPowerSeries p h), IsClosed (P : Set (padicIntMvPowerSeries p h)) → (∀ a, th p a ∈ P) → P = ⊤) ∧ (∀ f : padicIntMvPowerSeries p h, (∀ ev, Tq ev → ev f = 0) → f = 0) ∧
  (∀ h' (L : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] Fin h' → ℤ_[p]), ∃ π : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h', Continuous π ∧ ∀ a, π (th p a) = th p (L a)) ∧ (∀ (ev : padicIntMvPowerSeries p h →+* ℂ_[p]) (c : ℤ_[p]) f, Continuous ev → ev (c • f) = zC p c * ev f ∧ ‖ev f‖ ≤ 1) ∧ ∀ n : ℕ,
  (∀ ψ : Multiplicative (Fin h → ℤ_[p]) →* ℂ_[p], ψ ^ p ^ n = 1 → ∃! ev, IsPointOfLevel ev n ∧ ∀ a, ev (th p a) = ψ (.ofAdd a)) ∧ (∀ f, ∃! a : (Fin h → ZMod (p ^ n)) → ℤ_[p], ∀ ev, IsPointOfLevel ev n → ev f = ∑ᶠ y, zC p (a y) * ev (th p fun i => (y i).val)) ∧
  ∀ a : (Fin h → ZMod (p ^ n)) → ℂ_[p], (∀ ev, IsPointOfLevel ev n → ∑ᶠ y, a y * ev (th p fun i => (y i).val) = 0) → a = 0
def JetsDetectFlat : Prop := ForallPrimesAndRanks fun p _ h => (∃ D : DerivationFamily p h, IsInvariantDerivation D) ∧ ∀ (D : DerivationFamily p h) B ev, IsInvariantDerivation D → IsPSaturated B → Tq ev → (∀ S : Finset _, (∀ a ∈ S, a ∉ B) → ∃ ev', IsTorsionPointOnFlat ev B ev' ∧ ∀ a ∈ S, ev' (th p a) ≠ 1) ∧ ∀ F,
  ((∀ l, (∀ x ∈ l, B ≤ LinearMap.ker x) → jt ev D l F = 0) ↔ ∀ ev', IsTorsionPointOnFlat ev B ev' → jt ev' D [] F = 0) ∧ ((∃ ev', IsTorsionPointOnFlat ev B ev' ∧ jt ev' D [] F ≠ 0) → ∃ S : Finset _, (∀ a ∈ S, a ∉ B) ∧ ∀ ev', IsTorsionPointOnFlat ev B ev' → (∀ a ∈ S, ev' (th p a) ≠ 1) → jt ev' D [] F ≠ 0)
def WallEquation : Prop := ForallPrimesAndRanks fun p _ h => ∀ (ev : padicIntMvPowerSeries p h →+* ℂ_[p]) a, Tq ev → IsPSaturated (ℤ_[p] ∙ a) → a ≠ 0 → ∃ P, ¬ IsUnit P ∧ ∀ f, (∀ ev', IsTorsionPointOnFlat ev (ℤ_[p] ∙ a) ev' → ev' f = 0) → P ∣ f
structure LayerWithAutomorphism (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) where
  (h r : ℕ)
  ab : G → Fin h → ℤ_[p]
  χ : U →* padicIntMvPowerSeries p h
  t : MulAut U
  ι : ℂ_[p] →+* ℂ
  g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])
  σ : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h
  Q : ℚ
  af : IsFullHomologyCoordinates U ab
  pg : IsPureInducedAutomorphism ι g σ Q
  ct : Continuous t
  eq : ∀ y : U, χ y = th p (ab y) ∧ ab (t y) = g (ab y)
  rk : finrank (padicIntMvPowerSeries p h) (ContinuousTwistedCocycles χ) = r + 1
  li : HasLinearBettiGrowth p G
  pu : ∀ ev n ψ (τ : χ.ker → χ.ker), IsPointOfLevel ev n → ψ = ev.toMonoidHom.comp χ → (∀ y, (τ y).1 = (t ^ p ^ n) y) → (ψ = 1 → IsWeightFunctionSpace ι ⇑(t ^ p ^ n) (Q ^ p ^ n) (ContinuousTwistedCocycles ψ)) ∧ IsWeightFunctionSpace ι τ (Q ^ p ^ n) ((ContinuousTwistedCocycles ψ).map (LinearMap.funLeft _ _ (↑))) ∧
    (ψ ≠ 1 → ∀ F : End ℂ_[p] (ContinuousTwistedCocycles ψ), (∀ c, (F c).1 = c.1 ∘ ⇑(t ^ p ^ n)) → IsOfFinOrder (LinearMap.det F ^ 2 / (Q ^ (finrank ℂ_[p] (ContinuousTwistedCocycles ψ) - 1)) ^ p ^ n))
end ProPGrothendieck.CharacterVariety
