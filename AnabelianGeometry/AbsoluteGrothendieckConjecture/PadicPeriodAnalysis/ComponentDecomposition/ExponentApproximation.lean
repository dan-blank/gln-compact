import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Polynomials
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.QuotientNorm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def exponentIntegerApprox (S : W4Base p Cp G) : Prop :=
  ∀ n : ℕ, ∀ b ∈ S.lat n, ∀ ε : ℝ, 0 < ε → ∃ m : Fin S.h → ℤ,
    b - scaledLatticeVector S n m ∈ S.T ∧ S.gauss (S.expLin (S.lin (b - scaledLatticeVector S n m)) - 1) ≤ ε

theorem mono_sub_mono (S : W4Base p Cp G) (b : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono b f - S.mono b g = S.mono b (f - g) := by
  simp only [W4Base.mono, ← map_sub, AddMonoidAlgebra.single_sub]

theorem neg_eq_mono_C_neg_one_mul (S : W4Base p Cp G) (x : S.Ainf) :
    -x = S.mono 0 (MvPowerSeries.C (-1 : Cp)) * x := by
  have : S.mono 0 (MvPowerSeries.C (-1 : Cp)) = -1 := by
    rw [map_neg, map_one, W4Base.mono, AddMonoidAlgebra.single_neg, map_neg,
      ← AddMonoidAlgebra.one_def, map_one]
  rw [this, neg_one_mul]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
