import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FrattiniTrivialStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] (V : ℕ → Subgroup O)
def IsChainMeasure₂ (μ : ℕ → O → ℤ_[p]) : Prop := ∀ i x, (∀ v ∈ V i, μ i (x * v) = μ i x) ∧ ∀ j ≥ i, μ i x = ∑ᶠ v : V i ⧸ (V j).subgroupOf (V i), μ j (x * v.out)
end
structure FloorPairingModule (p : ℕ) [Fact p.Prime] (O : Type) [Group O] [TopologicalSpace O] (V : ℕ → Subgroup O) (s : MulAut O) (k : ℕ) where
  M : Type
  [m1 : AddCommGroup M] [m2 : Module ℤ_[p] M] [m3 : TopologicalSpace M] [m4 : IsTopologicalAddGroup M] [m5 : ContinuousSMul ℤ_[p] M] [m6 : CompactSpace M] [m7 : T2Space M]
  ρ : O →* End ℤ_[p] M
  I : ℕ → M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] ℤ_[p]
  (D S : End ℤ_[p] M)
  c : O → M
  η : M
  (q μ : ℤ_[p]ˣ)
  co : (∀ m, Continuous (ρ · m)) ∧ (∀ y, Continuous (ρ y)) ∧ (∀ i m, Continuous (I i m)) ∧ Continuous c
  iv : (∀ i y m m', I i (ρ y m) (ρ y m') = I i m m' ∧ I i m m' = -I i m' m ∧ I i (m + D m) (m' + D m') = I i m m' ∧ I i (S m) (S m') = μ * I i m m') ∧ (∀ m m', IsChainMeasure₂ V fun i x => I i (ρ x m) m') ∧ ∀ m, (∀ i, I i m = 0) → m = 0
  du : k ≠ 0 ∧ D ^ (k + 1) = 0 ∧ (∀ y, Commute D (ρ y)) ∧ (∀ y z, c (y * z) = c y + ρ y (c z)) ∧ ∀ y ∈ ⨅ i, V i, c y ∈ D.range
  sm : Bijective S ∧ S * D ^ k = q ^ k • (D ^ k * S) ∧ IsOfFinOrder (μ / q ^ (k + 2)) ∧ ∀ y, S * ρ y = ρ (s y) * S ∧ (D ^ k) (S (c y) + η - ρ (s y) η - q • c (s y)) = 0
attribute [instance] FloorPairingModule.m1 FloorPairingModule.m2 FloorPairingModule.m3 FloorPairingModule.m4 FloorPairingModule.m5 FloorPairingModule.m6 FloorPairingModule.m7
namespace FloorPairingModule
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k r : ℕ} (Γ : FloorPairingModule p O V s k) (h : Γ.M) (t : Fin (r + 1) → Γ.M) (g : Γ.M → Γ.M → ℕ → O → ℤ_[p])
def st (y : O) (a : Γ.M) : Γ.M := Γ.ρ y a + Γ.c y
def PowerKillsAffineDifference (a a' : Γ.M) : Prop := (Γ.D ^ k) (Γ.S a + Γ.η - Γ.q • a') = 0
def IsPowerCoboundary : Prop := ∀ y, (Γ.D ^ k) (Γ.c y) = Γ.ρ y h - h
def IsGreenFunction : Prop := Γ.D h = 0 ∧ (∀ i w, (Γ.D ^ k) w = 0 → Γ.I i h w = 0) ∧ ∀ a b, IsChainMeasure₂ V (g a b) ∧ (∀ i x, g a b i x = (-1) ^ (k + 1) * g b a i x⁻¹ ∧ (∀ y, g a (Γ.st y b) i x = g a b i (y⁻¹ * x)) ∧
  ∀ b', g a b i x - g a b' i x = Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) (b - b')) ∧ ∀ a', Γ.PowerKillsAffineDifference a a' → Γ.S (h + (Γ.D ^ k) a) = Γ.q ^ (k + 1) • (h + (Γ.D ^ k) a') ∧ ∀ b', Γ.PowerKillsAffineDifference b b' → ∀ i x, Γ.μ • g a b i x = Γ.q ^ (k + 2) • g a' b' i (s x)
end FloorPairingModule
end ProPGrothendieck.SO.A.B
