import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscGaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem OP_le_top (S : W4Base p Cp G) (F : Subfield Cp) : S.PolydiscTateAlgebra F ≤ S.PolydiscTateAlgebra ⊤ := by
  intro f hf
  exact ⟨(Subring.mem_inf.1 hf).1, fun I => Subfield.mem_top _⟩

theorem mono_mem_levelAlgebra (S : W4Base p Cp G) {n : ℕ} {F : Subfield Cp} {a : padicRationalSpace p S.h}
    {f : S.PS} (ha : a ∈ S.lat n) (hf : f ∈ S.PolydiscTateAlgebra F) : S.mono a f ∈ S.A n F :=
  Subring.subset_closure ⟨a, ha, f, hf, rfl⟩

theorem sum_mem_A (S : W4Base p Cp G) {n : ℕ} {F : Subfield Cp}
    (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (hf : ∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) : (∑ b ∈ s, S.mono b (f b)) ∈ S.A n F :=
  Subring.sum_mem _ fun b hb => mono_mem_levelAlgebra S (hf b hb).1 (hf b hb).2

theorem mono_zero_mul_sum (S : W4Base p Cp G) (q : S.PS)
    (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS) :
    S.mono 0 q * ∑ b ∈ s, S.mono b (f b) = ∑ b ∈ s, S.mono b (q * f b) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mono_mul_mono_eq, zero_add]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
