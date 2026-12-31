import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Derivations

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I] {h : ℕ}
def mv (ξ : Fin h ⊕ Fin h → R) : Fin h ⊕ Fin h → R := Sum.elim (-ξ ∘ .inr) (ξ ∘ .inl)
theorem mu_eq_dotProduct (ξ z : Fin h ⊕ Fin h → R) : mu ξ z = mv ξ ⬝ᵥ z := by simp [mu, mv, dotProduct, sub_eq_neg_add, Finset.sum_add_distrib]
end
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {h r : ℕ}
end ProPGrothendieck.SO.F
