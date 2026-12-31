import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ModuleProjectorStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ExponentialSumProjectorModule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseField
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem mono_mul_mono (a b : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a f * S.mono b g = S.mono (a + b) (f * g) := by
  simp only [W4Base.mono, ← map_mul, AddMonoidAlgebra.single_mul_single]

theorem C_mem_OP (c : Cp) : (MvPowerSeries.C c : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  ⟨MvPowerSeries.isRestricted_C S.rad c, fun _ => Subfield.mem_top _⟩

theorem mono_mem_levelAlgebra_top {n : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) {f : S.PS}
    (hf : f ∈ S.PolydiscTateAlgebra ⊤) : S.mono a f ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨a, ha, f, hf, rfl⟩

theorem scaledLatticeVector_mem (n : ℕ) (m : Fin S.h → ℤ) : scaledLatticeVector S n m ∈ S.lat n := by
  intro i
  have hp : p.Prime := Fact.out
  simp only [scaledLatticeVector, norm_mul, norm_zpow]
  have h1 : ‖(m i : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one _
  have h2 : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  rw [h2, inv_zpow', neg_neg, zpow_natCast]
  calc (p : ℝ) ^ n * ‖(m i : ℚ_[p])‖ ≤ (p : ℝ) ^ n * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

theorem scaledLatticeVector_sub₄ (n : ℕ) (m m' : Fin S.h → ℤ) :
    scaledLatticeVector S n m - scaledLatticeVector S n m' = scaledLatticeVector S n (m - m') := by
  funext i; simp [scaledLatticeVector, mul_sub]

theorem scaledLatticeVector_injective (n : ℕ) : Function.Injective (scaledLatticeVector S n) := by
  intro m m' h
  funext i
  have hp : p.Prime := Fact.out
  have h1 := congrFun h i
  simp only [scaledLatticeVector] at h1
  have hne : (p : ℚ_[p]) ^ (-(n : ℤ)) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  exact_mod_cast mul_left_cancel₀ hne h1

def levelScalarHom (C1 : Subfield Cp) (n : ℕ) : C1 →+* S.A n ⊤ where
  toFun c := ⟨S.mono 0 (MvPowerSeries.C (c : Cp)), mono_mem_levelAlgebra_top S (S.lat n).zero_mem
    (C_mem_OP S _)⟩
  map_one' := by
    apply Subtype.ext
    simp only [Subring.coe_one, map_one, W4Base.mono]
    rw [← AddMonoidAlgebra.one_def, map_one]
  map_mul' a b := by
    apply Subtype.ext
    simp only [Subring.coe_mul, Subfield.coe_mul, map_mul]
    rw [mono_mul_mono, add_zero]
  map_zero' := by
    apply Subtype.ext
    simp [W4Base.mono]
  map_add' a b := by
    apply Subtype.ext
    simp only [Subring.coe_add, Subfield.coe_add, map_add, W4Base.mono,
      AddMonoidAlgebra.single_add]

theorem scaledLatticeVector_scale (n k : ℕ) (hk : k ≤ n) (z : Fin S.h → ℤ) :
    scaledLatticeVector S n (fun i => (p : ℤ) ^ k * z i) = scaledLatticeVector S (n - k) z := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  funext i
  simp only [scaledLatticeVector]
  push_cast
  rw [← mul_assoc, ← zpow_natCast (p : ℚ_[p]) k, ← zpow_add₀ hp0]
  congr 2
  omega

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
