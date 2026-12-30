import AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace ThetaGeometricPoints.C2

open NumberField IntermediateField Five
section
variable (k : Type) [Field k] [NumberField k] [Algebra k Qb]

theorem galois : IsGalois k Qb := by
  have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k Qb

instance : SMulCommClass (Qb ≃ₐ[k] Qb) (𝓞 k) (𝓞 Qb) := ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k Qb a * x) = algebraMap k Qb a * g x
  rw [map_mul, g.commutes])⟩

variable {p : ℕ} [hp : Fact p.Prime] (e : Qb →+* PadicAlgCl p)
end

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {e : Qb →+* PadicAlgCl p} {e' : Qb →+* PadicAlgCl p'}
end ThetaGeometricPoints.C2
