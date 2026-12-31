import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.ExtensionByZero
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Derivations

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {E c c' e e' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {G : Subgroup (MulAut Q)} {L : (Q → ℂ_[p]) → Q → ℂ_[p]} {α β : ℂ_[p]} {θ d : MulAut Q →₀ ℂ_[p]}
variable (U L) in
def Lo : Prop := ∀ a, IsPolynomialAlongLayer a → IsPolynomialAlongLayer (L a) ∧ ((∀ y ∉ U, a y = 0) → ∀ y ∉ U, L a y = 0) ∧ ∀ b (t : ℂ_[p]), IsPolynomialAlongLayer b → IsPolynomialAlongLayer (t • a + b) ∧ L (t • a + b) = t • L a + L b
def IsCoefficientwiseImage (L : (Q → ℂ_[p]) → Q → ℂ_[p]) (c c' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧) : Prop := ∀ i n j, IsPolynomialAlongLayer (xt i n j c) ∧ xt i n j c' = L (xt i n j c)
variable (h : Lo U L) (a : IsCoefficientwiseImage L c c')
include h a
omit h a
variable [IsTopologicalGroup Q] (H : AdK p G) (o : IsOpen (U : Set Q))
include H o
variable (m : ∀ k ∈ θ.support ∪ d.support, k ∈ G)
include m
end ProPGrothendieck.SO.P
