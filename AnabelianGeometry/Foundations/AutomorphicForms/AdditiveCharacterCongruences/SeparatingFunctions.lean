import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.RiemannRochLargeDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem pow_mem_LSp_smul {D : B.HDiv ka K} {b : K} (hb : b ∈ B.LSp D) (k : ℕ) :
    b ^ k ∈ B.LSp (k • D) := by
  rw [mem_LSp_iff_inL₂] at hb ⊢
  intro V t ht
  rw [map_pow]
  calc V.1.valuation b ^ k ≤ (V.1.valuation t ^ (-(D V))) ^ k :=
        pow_le_pow_left₀ zero_le (hb V t ht) k
    _ = V.1.valuation t ^ (-((k • D) V)) := by
        rw [← zpow_natCast, ← zpow_mul, Finsupp.smul_apply, nsmul_eq_mul]
        congr 1
        ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
