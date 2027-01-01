import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.TraceForm
import Results.Clauses.AbelianVarieties.Endomorphisms.EndomorphismRing


noncomputable section
namespace AbelianMotives.ClassicalResults₂.FaltingsTheorems
open CategoryTheory AlgebraicGeometry MonObj

namespace Ring
section
variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] {E : Submonoid (Module.End k V)}

omit [CharZero k] in
theorem semisimple [FiniteDimensional k V] (R : Subalgebra k (Module.End k V))
    (h : ∀ x ∈ R, (∀ g ∈ R, LinearMap.trace k V (x * g) = 0) → x = 0) : IsSemisimpleRing R := by
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2 (eq_bot_iff.2 fun x hx => Subtype.ext (h _ x.2 fun g hg => ?_))
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  have m : (⟨g, hg⟩ * x) ^ n ∈ Ring.jacobson R ^ n := Ideal.pow_mem_pow (Ideal.mul_mem_left _ _ hx) n
  rw [hn] at m
  have z : IsNilpotent (g * x.1) := ⟨n, congrArg Subtype.val (show ((⟨g, hg⟩ : R) * x) ^ n = 0 from m)⟩
  rw [LinearMap.trace_mul_comm]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent z).eq_zero
end

open MainClauses.AbelianCuspForms Rosati.TraceForm
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
  [AddCommGroup W] [Module ℚ_[ℓ] W] {ρ : Representation ℚ_[ℓ] (GaloisGroup K) V} {τ : Representation ℚ_[ℓ] (GaloisGroup K) W}
  {A : AbelianVariety K}

end Ring

end AbelianMotives.ClassicalResults₂.FaltingsTheorems
