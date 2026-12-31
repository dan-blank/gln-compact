import ForMathlib.NumberTheory.Buildings.Gauge
import ForMathlib.NumberTheory.Buildings.AffineWeyl
import ForMathlib.NumberTheory.Buildings.Decomposition

open Module

namespace Science.Buildings

section Building

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V]

theorem cartan_decomposition {π : R} (hπ : Irreducible π) {n : ℕ} (g : GL (Fin n) K) :
    ∃! a : Fin n → ℤ, Antitone a ∧ ∃ k₁ k₂ : GL (Fin n) R,
      g.1 = k₁.1.map (algebraMap R K) * Matrix.diagonal (fun i => algebraMap R K π ^ a i) *
        k₂.1.map (algebraMap R K) :=
  letI := normedField R K
  haveI := isUltrametricDist_normedField R K
  haveI := integers_normedField R K
  cartan_decomposition' hπ g

end Building

end Science.Buildings
