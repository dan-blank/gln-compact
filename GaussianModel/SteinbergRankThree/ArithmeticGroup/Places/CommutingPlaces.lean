import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.Basic

namespace SteinbergRankThree.Split

open NumberField IsDedekindDomain GaussianFoundations.Ideles
open scoped MatrixGroups

variable [Datum]

section
variable {K L : Type} [CommRing K] [TopologicalSpace K] [CommRing L] [TopologicalSpace L] (s : Split K) (t : Split L)

theorem val_eq_zero {r} : s.val r = 0 ↔ s.idem * r = 0 :=
  ⟨fun e => (s.idem_mul_eq (e.trans s.val.map_zero.symm)).trans (mul_zero _), fun e => by simpa using congrArg s.val e⟩

def Apart : Prop := s.val t.idem = 0

namespace Apart

variable {s t} (a : s.Apart t)
include a

theorem symm : t.Apart s := t.val_eq_zero.2 ((mul_comm ..).trans (s.val_eq_zero.1 a))
theorem mat_single (m) : s.mat (t.single m) = 0 := by rw [← t.mat_single m, single_mat, mat_smul, a, zero_smul]
theorem single_mul (m n) : s.single m * t.single n = 0 := by rw [s.single_mul, a.mat_single]; simp
end Apart

end

variable {K L : Type} [NormedField K] [NormedField L] {s : Split K} {t : Split L} {v w : Place E} {N : ℕ}

namespace IsAt

variable (a : s.IsAt v)
include a

theorem ne_lam : v ≠ lam := by rintro rfl; simpa using a 1
theorem val_eq_zero {r} : s.val r = 0 ↔ Away.fin v a.ne_lam r = 0 := by rw [← norm_eq_zero, a, norm_eq_zero]; rfl
theorem val_eq_iff {r r'} : s.val r = s.val r' ↔ Away.fin v a.ne_lam r = Away.fin v a.ne_lam r' := by simpa [sub_eq_zero] using a.val_eq_zero (r := r - r')
theorem idem_eq : s.idem = Scal.single v 1 := by
  have p := s.val_eq_zero.1 (a.val_eq_zero (r := 1 - Scal.single v 1) |>.2 (by simp))
  have q : Scal.single v (Away.fin v a.ne_lam s.idem) = Scal.single v 1 * s.idem := (Scal.factor v a.ne_lam).single_val s.idem
  rw [a.val_eq_iff (r' := 1) |>.1 (by simp), map_one] at q
  linear_combination p - q

end IsAt

end SteinbergRankThree.Split
