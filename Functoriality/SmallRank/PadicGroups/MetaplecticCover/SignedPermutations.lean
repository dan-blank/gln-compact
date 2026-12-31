import Functoriality.SmallRank.PadicGroups.MetaplecticCover.SiegelCharacter
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
open LA
def IsSignedPermutationOf (w : Sp n (Fv F v)) (π : Equiv.Perm (Fin n ⊕ Fin n)) (ε : Fin n ⊕ Fin n → Fv F v) : Prop :=
  (∀ a, ε a = 1 ∨ ε a = -1) ∧ ∀ a b, w.val a b = if b = π a then ε a else 0
theorem SPerm.sp {w : Sp n (Fv F v)} (h : IsSignedPermutation v w) : ∃ π ε, IsSignedPermutationOf w π ε := by
  obtain ⟨π, h⟩ := h
  refine ⟨π, fun a => w.val a (π a), fun a => (h a).1, fun a b => ?_⟩
  split_ifs with e
  · rw [e]
  · exact (h a).2 b e
section sp
variable {w : Sp n (Fv F v)} {π : Equiv.Perm (Fin n ⊕ Fin n)} {ε : Fin n ⊕ Fin n → Fv F v}
theorem IsSignedPermutationOf.sq (h : IsSignedPermutationOf w π ε) (a) : ε a * ε a = 1 := by rcases h.1 a with e | e <;> simp [e]
theorem IsSignedPermutationOf.norm (h : IsSignedPermutationOf w π ε) (a) : ‖ε a‖ = 1 := by rcases h.1 a with e | e <;> simp [e]
theorem IsSignedPermutationOf.ne (h : IsSignedPermutationOf w π ε) (a) : ε a ≠ 0 := by rcases h.1 a with e | e <;> simp [e]
theorem IsSignedPermutationOf.mul_l (h : IsSignedPermutationOf w π ε) (g : Matrix _ (Fin n ⊕ Fin n) (Fv F v)) (a b) :
    (w.val * g) a b = ε a * g (π a) b := by simp only [mul_apply, h.2]; simp [-Fintype.sum_sum_type]
theorem IsSignedPermutationOf.vec (h : IsSignedPermutationOf w π ε) (x : Fin n ⊕ Fin n → Fv F v) (b) : (x ᵥ* w.val) (π b) = x b * ε b := by
  simp only [vecMul, dotProduct, h.2]; simp [-Fintype.sum_sum_type]
theorem IsSignedPermutationOf.mul_r (h : IsSignedPermutationOf w π ε) (g : Matrix (Fin n ⊕ Fin n) _ (Fv F v)) (a b) :
    (g * w.val) a (π b) = g a b * ε b := h.vec (g a) b
theorem IsSignedPermutationOf.conj (h : IsSignedPermutationOf w π ε) (g : Sp n (Fv F v)) (a b) :
    (w * g * w⁻¹).val a b = ε a * ε b * g.val (π a) (π b) := by
  have e : (w * g * w⁻¹).val * w.val = w.val * g.val :=
    congrArg Subtype.val (inv_mul_cancel_right (w * g) w)
  have := h.mul_r (w * g * w⁻¹).val a b
  rw [e, h.mul_l] at this
  rw [← mul_one ((w * g * w⁻¹).val a b), ← h.sq b, ← mul_assoc, ← this]; ring
theorem J_ne {a b : Fin n ⊕ Fin n} : Matrix.J (Fin n) (Fv F v) a b ≠ 0 ↔ b = a.swap := by
  rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.J, one_apply, eq_comm]
theorem IsSignedPermutationOf.swap (h : IsSignedPermutationOf w π ε) (a) : π a.swap = (π a).swap := by
  have h2 := SymplecticGroup.mem_iff.1 w.2
  have h3 := congrFun₂ h2 a a.swap
  rw [mul_assoc, h.mul_l, ← transpose_apply (_ * _), transpose_mul, transpose_transpose, h.mul_l,
    transpose_apply] at h3
  refine (J_ne (v := v)).1 fun z => (J_ne (v := v)).2 rfl (h3.symm.trans ?_)
  rw [z]; simp
end sp
end G1
end SymplecticTransfer
