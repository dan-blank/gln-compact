import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiltrationStepsFreeFinite

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (g : S[X])

variable {g} (hg : g.Monic)
include hg

def eb : AdjoinRoot g ≃ₗ[R] (Fin (AdjoinRoot.powerBasis' hg).dim → S) :=
  ((AdjoinRoot.powerBasis' hg).basis.equivFun).restrictScalars R

def psi (N : Submodule R S) : (Fin (AdjoinRoot.powerBasis' hg).dim → N) →ₗ[R] AdjoinRoot g :=
  (eb hg).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => N.subtype ∘ₗ LinearMap.proj i)

end FiltrationStepsFreeFinite
end G
end PadicSections
