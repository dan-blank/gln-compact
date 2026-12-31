import Mathlib

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
open Module Function Submodule
open scoped Classical
section
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {V U W : Type} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W] [Module K W]
theorem linearIndependent_of_dual_contraction {I M : Type} [AddCommGroup M] [Module k M] {b : I → M} (h : LinearIndependent k b) {w : I → W} (G : (K →ₗ[k] k) → W →ₗ[k] M) (e : ∀ f c i, G f (c • w i) = f c • b i) : LinearIndependent K w :=
  linearIndependent_iff'.2 fun s c o i m => (forall_dual_apply_eq_zero_iff k _).1 fun f => linearIndependent_iff'.1 h s (f <| c ·) (by simpa only [map_sum, e, map_zero] using congrArg (G f) o) i m
end
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
