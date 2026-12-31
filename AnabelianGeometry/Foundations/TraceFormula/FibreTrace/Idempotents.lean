import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TrFibA

open Polynomial

variable {R : Type} [CommRing R] {G : R[X]}

def rt (x : AdjoinRoot G →ₐ[R] R) : R := x (AdjoinRoot.root G)

def hq (x : AdjoinRoot G →ₐ[R] R) : R[X] := G /ₘ (X - C (rt x))

lemma aeval_pt (x : AdjoinRoot G →ₐ[R] R) (q : R[X]) :
    x (aeval (AdjoinRoot.root G) q) = q.eval (rt x) := by
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]; rfl

lemma aeval_self : aeval (AdjoinRoot.root G) G = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

lemma isRoot_of_adjoinRoot_algHom (x : AdjoinRoot G →ₐ[R] R) : G.IsRoot (rt x) := by
  show G.eval (rt x) = 0
  rw [← aeval_pt, aeval_self, map_zero]

lemma factor (x : AdjoinRoot G →ₐ[R] R) : (X - C (rt x)) * hq x = G :=
  mul_divByMonic_eq_iff_isRoot.mpr (isRoot_of_adjoinRoot_algHom x)

lemma hom_ext (x y : AdjoinRoot G →ₐ[R] R) (h : rt x = rt y) : x = y :=
  AdjoinRoot.algHom_ext h

end TrFibA
end G
end PadicSections
