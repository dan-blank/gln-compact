import AbcConjecture.NumberFields.Torelli.Defs

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Matrix
open scoped Manifold Topology

variable {g : ℕ}

namespace Surf
variable (S : Surf)

def genus : ℕ := Module.finrank ℂ (Submodule.span ℂ {a | ∀ P, S.HolAt 1 a P})

end Surf

def JacobianExists : Prop := ∀ S : Surf, ∃ (Λ : AddSubgroup (EuclideanSpace ℂ (Fin S.genus))) (c : Curve Λ),
  Principal Λ ∧ c.toSurf = S ∧ c.Minimal

def GenusOccurs : Prop := ∀ g, 2 ≤ g → ∃ S : Surf, S.genus = g

end AbcNumberFields.Torelli
