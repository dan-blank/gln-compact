import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.EigenvectorLifting
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Intertwining

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g R : ℕ}

abbrev multiIndexDegLe (g k : ℕ) : Type := {K : Fin g →₀ ℕ // K ∈ multiIndicesDegreeLe g k}

def extendByZeroMultiIndex {k : ℕ} (y : Fin R × multiIndexDegLe g k → ℂ_[p]) (l : Fin R) (K : Fin g →₀ ℕ) : ℂ_[p] :=
  if h : K ∈ multiIndicesDegreeLe g k then y (l, ⟨K, h⟩) else 0

theorem extendByZeroMultiIndex_add {k : ℕ} (y y' : Fin R × multiIndexDegLe g k → ℂ_[p]) (l : Fin R) (K : Fin g →₀ ℕ) :
    extendByZeroMultiIndex (y + y') l K = extendByZeroMultiIndex y l K + extendByZeroMultiIndex y' l K := by
  unfold extendByZeroMultiIndex; split_ifs <;> simp

theorem extendByZeroMultiIndex_smul {k : ℕ} (c : ℂ_[p]) (y : Fin R × multiIndexDegLe g k → ℂ_[p]) (l : Fin R)
    (K : Fin g →₀ ℕ) : extendByZeroMultiIndex (c • y) l K = c * extendByZeroMultiIndex y l K := by
  unfold extendByZeroMultiIndex; split_ifs <;> simp

theorem snd_mem_multiIndicesDegreeLe_of_mem_antidiagonal {k : ℕ} {K : Fin g →₀ ℕ} (hK : K ∈ multiIndicesDegreeLe g k)
    {q : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)} (hq : q ∈ Finset.HasAntidiagonal.antidiagonal K) : q.2 ∈ multiIndicesDegreeLe g k := by
  rw [mem_multiIndicesDegreeLe_iff]
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  have := multiIndexTotalDegree_add_eq q.1 q.2
  rw [h1] at this
  have := mem_multiIndicesDegreeLe_iff.1 hK
  omega

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
