import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages

noncomputable section
namespace ProPGrothendieck.SO.P
open Filter Topology Module ProPGrothendieck.SO.C
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [NormedRing M] [NormedAlgebra ℂ_[p] M] {u v A B : M} {β γ a : ℂ_[p]} {n : ℕ}
variable (p u A) in
def IsLogarithmLimit : Prop := Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (u ^ p ^ k - 1)) atTop (𝓝 A)
variable (p u A) in
def IsLogarithmOfPower : Prop := ∃ n ≠ 0, IsLogarithmLimit p (u ^ (n : ℕ)) (n • A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ_[p] W] [FiniteDimensional ℂ_[p] W] {K L : W →L[ℂ_[p]] W} (h : IsLogarithmOfPower p K L) {x : W}
include h
end ProPGrothendieck.SO.P
