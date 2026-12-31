import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace StableImageTrace

open Polynomial

def TrBlk : Prop :=
  ∀ (R : Type) [CommRing R] (A0 A : Type) [CommRing A0] [CommRing A] [Algebra R A0] [Algebra A0 A]
    [Algebra R A] [IsScalarTower R A0 A] (d : ℕ) (m : Module.Basis (Fin d) A0 A)
    (F : Submodule R A0) [Module.Free R F] [Module.Finite R F]
    (φ : Fin d → Fin d → Module.End R A0) (Φ : Module.End R A),
    (∀ k l, ∀ c ∈ F, φ k l c ∈ F) →
    (∀ (c : A0) l, Φ (c • m l) = ∑ k, φ k l c • m k) →
    ∀ (hF : ∀ x ∈ (⨆ l, F.map ((LinearMap.toSpanSingleton A0 A (m l)).restrictScalars R)),
        Φ x ∈ ⨆ l, F.map ((LinearMap.toSpanSingleton A0 A (m l)).restrictScalars R))
      (hφ : ∀ l, ∀ c ∈ F, φ l l c ∈ F),
    LinearMap.trace R _ (Φ.restrict hF) = ∑ l, LinearMap.trace R F ((φ l l).restrict (hφ l))

end StableImageTrace
end G
end PadicSections
