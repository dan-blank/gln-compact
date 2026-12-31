import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {K : Type} [Field K] {h : ℕ} {T N : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
def muBilinForm (R : Type) [CommRing R] (h : ℕ) : LinearMap.BilinForm R (Fin h ⊕ Fin h → R) := LinearMap.mk₂ R mu (fun _ _ _ => by simp only [mu, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
  (fun _ _ _ => by simp only [mu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring) (fun _ _ _ => by simp only [mu, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
  fun _ _ _ => by simp only [mu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
variable (t : ∀ u v, muBilinForm K h (T *ᵥ u) v + muBilinForm K h u (T *ᵥ v) = muBilinForm K h u v) (s : ∀ u v, muBilinForm K h (N *ᵥ u) v + muBilinForm K h u (N *ᵥ v) = 0) (c : N * T - T * N = N)
include t s c
end ProPGrothendieck.SO.F
