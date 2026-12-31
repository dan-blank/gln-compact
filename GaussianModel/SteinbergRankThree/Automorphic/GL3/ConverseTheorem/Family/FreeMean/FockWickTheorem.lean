import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.AlternatingFunctions
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.HeckePolynomialSize

noncomputable section
namespace AutomorphicGLn.Family.Free
open AutomorphicGLn.Statement AutomorphicGLn.Converse MvPolynomial Function
open scoped Classical

variable {k : Type} [Field k] {n : ℕ}

variable (k n) in
abbrev State := (Place k → Fin n → ℤ) → ℂ

variable {Φ Ψ : State k n} {v w : Place k} {l l' : ℤ}

def slice (Φ : State k n) (v : Place k) (ν : Place k → Fin n → ℤ) (μ : Fin n → ℤ) : ℂ := Φ (update ν v μ)

def atOne (v : Place k) (T : ((Fin n → ℤ) → ℂ) → (Fin n → ℤ) → ℂ) (Φ : State k n) : State k n := fun ν => T (slice Φ v ν) (ν v)

theorem slice_atOne (T) (ν) : slice (atOne v T Φ) v ν = T (slice Φ v ν) := by
  ext μ; unfold atOne slice; simp

structure Good (v : Place k) (Φ : State k n) : Prop where
  alt (ν) : Alt (slice Φ v ν)
  nonneg (ν) : Φ ν ≠ 0 → ∀ i, 0 ≤ ν v i

theorem ne_zero_of_add {a b : ℂ} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by grind

theorem Good.add (h : Good v Φ) (h' : Good v Ψ) : Good v (Φ + Ψ) :=
  ⟨fun ν σ μ => (congrArg₂ (· + ·) (h.alt ν σ μ) (h'.alt ν σ μ)).trans (mul_add _ _ _).symm,
    fun ν z => (ne_zero_of_add z).elim (h.nonneg ν) (h'.nonneg ν)⟩

def ann (x : Power k) : Module.End ℂ (State k n) where
  toFun := atOne x.1 (mulPowerSumAdjoint x.2)
  map_add' _ _ := by ext; simp [atOne, mulPowerSumAdjoint, slice, ite_add_zero, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [atOne, mulPowerSumAdjoint, slice, Finset.mul_sum]

theorem ann_apply (x : Power k) (Φ : State k n) (ν) : ann x Φ ν = mulPowerSumAdjoint x.2 (slice Φ x.1 ν) (ν x.1) := rfl

theorem of_ann_ne_zero {x : Power k} {ν} (z : ann x Φ ν ≠ 0) :
    ∃ a, 0 ≤ ν x.1 a ∧ Φ (update ν x.1 (ν x.1 + Pi.single a ((x.2 : ℕ) : ℤ))) ≠ 0 := by
  rw [ann_apply, mulPowerSumAdjoint] at z
  obtain ⟨a, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  exact ⟨a, ite_ne_right_iff.1 z⟩

theorem Good.ann (h : Good v Φ) (x : Power k) : Good v (ann x Φ) where
  alt ν := by
    by_cases e : x.1 = v
    · subst e; exact slice_atOne (Φ := Φ) (mulPowerSumAdjoint x.2) ν ▸ (h.alt ν).mulPowerSumAdjoint_alternating _
    intro σ μ
    simp only [slice, ann_apply, mulPowerSumAdjoint, update_of_ne e, Finset.mul_sum, update_comm (Ne.symm e), mul_ite, mul_zero]
    exact Finset.sum_congr rfl fun a _ => if_congr .rfl (h.alt _ σ μ) rfl
  nonneg ν z i := by
    obtain ⟨a, ha, z⟩ := of_ann_ne_zero z
    have := h.nonneg _ z i
    by_cases e : v = x.1 <;> by_cases c : i = a <;> simp [e, c] at this ⊢ <;> omega

variable [NumberField k]

end AutomorphicGLn.Family.Free
