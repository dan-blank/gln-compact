import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.RelatorDerivativeStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.AffineGroup
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Layers.DeepGroup
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Lemmas.Part04

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U Finset
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open scoped Classical
section
variable {R C V I J : Type} [CommRing R] [CommRing C] [Fintype I] [Fintype J] (ψ g : I → V → R) (ω : V → R) (δ : J → V →₀ ℤ)
def rm (u : V) : Matrix (Finset I) (Finset I) R := of fun S K => if K ⊆ S then ω u * (∏ i ∈ K, ψ i u) * ∏ i ∈ S \ K, g i u else 0
def dl (T : Finset I) (j : J) (K : Finset I) : R := (δ j).sum fun u n => n • rm ψ g ω u T K
def ph (s : I → R) (S : Finset I) (a : Finset I → R) : R := ∑ J ∈ S.powerset, (∏ j ∈ S \ J, s j) * a J
variable {ψ g ω δ}
end
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] [Fintype I] {ψ : I → Pt p V} {g : I → V → ℂ_[p]} {ω : Pt p V} {b : V → Finset I → ℂ_[p]}
end ProPGrothendieck.SO.X
