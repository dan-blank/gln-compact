import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.Defs
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs
import AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.SeparatingFunctions

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem mul_mem_riemannRochSpace_add₃ {D D' : B.HDiv ka K} {s t : K} (hs : s ∈ B.LSp D) (ht : t ∈ B.LSp D') :
    s * t ∈ B.LSp (D + D') := by
  rw [FunctionFieldLFunctionRoots.mem_LSp_iff_inL₂] at hs ht ⊢
  intro V u hu
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (B.Voc_unif_ne_zero V hu)]
  exact mul_le_mul' (hs V u hu) (ht V u hu)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
