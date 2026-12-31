import ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.MirabolicSupport
import ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerVectorSizeBound
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.SplitInversionFormula

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

def Bd (N m e : ℕ) : ℕ := (m + 1) * (N * (e * (m + 1)))

theorem torus_box {m e N : ℕ} (hN : (Q.x.q : ℝ) ≤ (Q.y.q : ℝ) ^ N) {a : Fin m → ℤ}
    (hp : (∏ i, ((Q.y.q : ℝ)⁻¹) ^ a i) = 1) (ha : ∀ i, (Q.y.q : ℝ) ^ a i ≤ (Q.x.q : ℝ) ^ (e * (m + 1))) (i : Fin m) :
    -(Bd N m e : ℤ) ≤ a i ∧ a i ≤ (Bd N m e : ℤ) := by
  have hy : (1 : ℝ) < Q.y.q := ArtinGaloisProofs.TorusConjugationUnipotent.one_lt_q
  have hA : ∀ j, a j ≤ ((N * (e * (m + 1)) : ℕ) : ℤ) := by
    intro j
    have h1 : (Q.y.q : ℝ) ^ a j ≤ (Q.y.q : ℝ) ^ ((N * (e * (m + 1)) : ℕ) : ℤ) := by
      rw [zpow_natCast, pow_mul]
      exact (ha j).trans (pow_le_pow_left₀ qpos.le hN _)
    exact (zpow_le_zpow_iff_right₀ hy).1 h1
  have hsum : ∑ j, a j = 0 := by
    have h2 : ∀ s : Finset (Fin m), (∏ j ∈ s, ((Q.y.q : ℝ)⁻¹) ^ a j) = ((Q.y.q : ℝ)⁻¹) ^ ∑ j ∈ s, a j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, _root_.zpow_add₀ (by positivity)]
    rw [h2] at hp
    exact (zpow_eq_one_iff_right₀ (by positivity) (by simpa using hy.ne')).1 hp
  have h3 : a i + ∑ j ∈ Finset.univ.erase i, a j = 0 := by rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum]
  have h4 : ∑ j ∈ Finset.univ.erase i, a j ≤ ((m * (N * (e * (m + 1))) : ℕ) : ℤ) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hA j).trans ?_
    rw [nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (by have := Finset.card_le_univ (Finset.univ.erase i); simp at this ⊢) (by positivity)
  have h5 := hA i
  unfold Bd
  push_cast at h4 h5 ⊢
  constructor <;> nlinarith

end ArtinGaloisProofs.WhittakerVectorSizeBound
