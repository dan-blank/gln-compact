import GaussianModel.AllRanks.TestFunctions.Defs

noncomputable section

namespace Grand.Zeta

open 𝔸 MeasureTheory Matrix Filter Topology
open scoped ENNReal

variable {n k : ℕ} {γ : GL (Fin n) 𝔸}

instance (priority := high) : MeasurableSpace (GL (Fin n) 𝔸) := borel _
instance (priority := high) : BorelSpace (GL (Fin n) 𝔸) := ⟨rfl⟩

instance : SecondCountableTopology (GL (Fin n) 𝔸) :=
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝔸) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝔸))
  have := (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) 𝔸)).symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

def leftScalarRay (u : ℝ) : GL (Fin n) 𝔸 := ⟨diagonal fun _ => (Real.exp (u / n), 1), diagonal fun _ => (Real.exp (-u / n), 1),
  by simp [neg_div, Real.exp_neg, Prod.mk_one_one], by simp [neg_div, Real.exp_neg, Prod.mk_one_one]⟩

def lsize (γ : GL (Fin n) 𝔸) : ℝ := 1 + ∑ i, ∑ j, (|(γ.1 i j).1| + |(γ⁻¹.1 i j).1|)

theorem coe_leftScalarRay (u : ℝ) : (leftScalarRay u : GL (Fin n) 𝔸).1 = diagonal fun _ => (Real.exp (u / n), 1) := rfl
theorem leftScalarRay_add (u v : ℝ) : (leftScalarRay (u + v) : GL (Fin n) 𝔸) = leftScalarRay u * leftScalarRay v := Units.ext (by simp [coe_leftScalarRay, add_div, Real.exp_add])
@[simp] theorem leftScalarRay_zero : (leftScalarRay 0 : GL (Fin n) 𝔸) = 1 := by simpa using leftScalarRay_add (n := n) 0 0
theorem leftScalarRay_comm (u : ℝ) (γ : GL (Fin n) 𝔸) : Commute (leftScalarRay u) γ := Units.ext (Matrix.ext fun i j => by simp [coe_leftScalarRay, mul_comm])
@[fun_prop] theorem continuous_leftScalarRay : Continuous (leftScalarRay (n := n)) :=
  Units.continuous_iff.2 ⟨.matrix_diagonal (by fun_prop), .matrix_diagonal (by fun_prop)⟩

@[simp] theorem finiteGL_leftScalarRay (u : ℝ) : finiteGL (leftScalarRay u : GL (Fin n) 𝔸) = 1 := by
  ext i j; change ((leftScalarRay u).1 i j).2 = _; by_cases h : i = j <;> simp [coe_leftScalarRay, h]

@[simp] theorem absDet_leftScalarRay [NeZero n] (u : ℝ) : absDet (leftScalarRay u : GL (Fin n) 𝔸) = Real.exp u := by
  have : leftScalarRay u = joinGL (GeneralLinearGroup.scalar (Fin n) (.mk0 _ (Real.exp_ne_zero (u / n)))) 1 :=
    Units.ext (Matrix.ext fun i j => by by_cases h : i = j <;> simp [coe_leftScalarRay, joinGL, h, Prod.mk_zero_zero])
  rw [this, absDet_joinGL _ (one_mem _)]
  simp [← Real.exp_nat_mul, mul_div_cancel₀, NeZero.ne]

@[simp] theorem leftSize_inv (γ : GL (Fin n) 𝔸) : lsize γ⁻¹ = lsize γ := by simp only [lsize, inv_inv]; congr! 3; exact add_comm ..

@[fun_prop] theorem continuous_leftSize : Continuous (lsize (n := n)) := continuous_const.add <| continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
  (Units.continuous_val.matrix_elem i j).fst.abs.add (Units.continuous_coe_inv.matrix_elem i j).fst.abs

end Grand.Zeta
