import ForMathlib.Compatibility.MemLp

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

section
variable {R : Subring (PadicAlgCl p)} {m : ℕ}

def IsCongruentOneModPow (K : ℕ) (A : Matrix (Fin m) (Fin m) R) : Prop :=
  ∃ M : Matrix (Fin m) (Fin m) R, A - 1 = (p : R) ^ K • M

theorem isCongruentOneModPow_mul (K : ℕ) (A B : Matrix (Fin m) (Fin m) R) (hA : IsCongruentOneModPow (p := p) K A)
    (hB : IsCongruentOneModPow (p := p) K B) : IsCongruentOneModPow (p := p) K (A * B) := by
  obtain ⟨M, hM⟩ := hA
  obtain ⟨M', hM'⟩ := hB
  have hA' : A = 1 + (p : R) ^ K • M := by rw [← hM]; abel
  have hB' : B = 1 + (p : R) ^ K • M' := by rw [← hM']; abel
  refine ⟨M + M' + (p : R) ^ K • (M * M'), ?_⟩
  rw [hA', hB']
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  abel

def RepCongruenceSubgroup {HH : Type} [Group HH] (f : HH →* Matrix (Fin m) (Fin m) R) (K : ℕ) : Subgroup HH where
  carrier := {h | IsCongruentOneModPow (p := p) K (f h)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' {a b} ha hb := by
    show IsCongruentOneModPow K (f (a * b))
    rw [map_mul]; exact isCongruentOneModPow_mul K _ _ ha hb
  inv_mem' {a} ha := by
    obtain ⟨M, hM⟩ := ha
    refine ⟨-(f a⁻¹ * M), ?_⟩
    have h1 : f a⁻¹ * f a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hA : f a = 1 + (p : R) ^ K • M := by rw [← hM]; abel
    have : f a⁻¹ * (1 + (p : R) ^ K • M) = 1 := by rw [← hA, h1]
    rw [mul_add, mul_one, Matrix.mul_smul] at this
    rw [smul_neg, ← this]; abel

instance RepCongruenceSubgroup_normal {HH : Type} [Group HH] (f : HH →* Matrix (Fin m) (Fin m) R) (K : ℕ) :
    (RepCongruenceSubgroup (p := p) f K).Normal where
  conj_mem a ha g := by
    obtain ⟨M, hM⟩ := ha
    refine ⟨f g * M * f g⁻¹, ?_⟩
    show f (g * a * g⁻¹) - 1 = _
    have hA : f a = 1 + (p : R) ^ K • M := by rw [← hM]; abel
    have h1 : f g * f g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [map_mul, map_mul, hA, mul_add, mul_one, add_mul, h1, Matrix.mul_smul, Matrix.smul_mul]
    abel

end

end Hzk
end G
end PadicSections
