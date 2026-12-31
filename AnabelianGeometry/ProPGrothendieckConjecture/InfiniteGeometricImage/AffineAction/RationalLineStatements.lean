import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P
open ProPGrothendieck.HyperbolicCurves (lg lw)
section
variable {k : Type} [Field k] (α β : k) {r : ℕ} (μ : Fin r → k) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧))
def OnPositiveRationalLine : Prop := ∃ (a b : ℕ) (η : k), 0 < a ∧ a < b ∧ α = a * η ∧ β = b * η
def HasFiniteRankStableSet (S : Submodule (PolynomialPowerSeries k⟦X⟧) (Fin r → PolynomialPowerSeries k⟦X⟧)) : Prop := ∃ (A : Subalgebra k k⟦X⟧) (m : ℕ) (M : AddSubgroup (Fin r → PolynomialPowerSeries k⟦X⟧)), Transcendental A (X : k⟦X⟧) ∧ (∀ x ∈ M, x ∈ S ∧ de α β μ B 0 x ∈ M ∧ ∀ f, mp A.val.toRingHom f • x ∈ M) ∧
  (∀ x : Fin m → M, ∃ f : Fin m → PolynomialPowerSeries A, f ≠ 0 ∧ ∑ i, mp A.val.toRingHom (f i) • (x i).1 = 0) ∧ ∀ x ∈ S, ∃ f ≠ 0, ∃ y ∈ Submodule.span (PolynomialPowerSeries k⟦X⟧) (M : Set (Fin r → PolynomialPowerSeries k⟦X⟧)), ∀ a, X ∣ C f * x a - y a
def PowersBoundedDegree : Prop := ∃ D, ∀ N a b i n j, cf i n j ((de α β μ B 0)^[N] (Pi.single b 1) a) ≠ 0 → i ≤ D
end
def BoundedDegreeOfFiniteRank : Prop := P.ForallAlgClosedWeights fun k _ α β r => ∀ (μ : Fin r → k) B, OnPositiveRationalLine α β → Tm α β (β - α) μ μ B = 0 → HasFiniteRankStableSet α β μ B ⊤ → PowersBoundedDegree α β μ B
end ProPGrothendieck.SO.A
