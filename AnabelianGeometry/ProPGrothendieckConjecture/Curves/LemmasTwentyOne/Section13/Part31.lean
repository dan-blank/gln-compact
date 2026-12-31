import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Finset ProPGrothendieck.CurveTowers.U.V
variable {F : Type} [Field F]
def mlC (w : AbsoluteValue F ℝ) (r c : ℝ) (q : ℕ) (a b : F) : Prop := w b ≤ r ^ q ∧ w (a - b) ≤ c * r ^ q
section
variable {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {r c : ℝ} {q q' : ℕ} {a b a' b' : F}
include na
theorem absValue_add_le_of_le {s : ℝ} (h : w a ≤ s) (h' : w b ≤ s) : w (a + b) ≤ s := (na a b).trans (max_le h h')
theorem mlC.add (h : mlC w r c q a b) (h' : mlC w r c q a' b') : mlC w r c q (a + a') (b + b') :=
  ⟨absValue_add_le_of_le na h.1 h'.1, by rw [add_sub_add_comm]; exact absValue_add_le_of_le na h.2 h'.2⟩
theorem mlC.trans (h : w (a - b) ≤ c * r ^ q) (h' : mlC w r c q b a') : mlC w r c q a a' :=
  ⟨h'.1, by rw [← sub_add_sub_cancel a b]; exact absValue_add_le_of_le na h h'.2⟩
theorem mlC.left (c1 : c ≤ 1) (h : mlC w r c q a b) : w a ≤ r ^ q := by
  rw [← sub_add_cancel a b]
  exact absValue_add_le_of_le na (h.2.trans (mul_le_of_le_one_left ((w.nonneg _).trans h.1) c1)) h.1
theorem mlC.mul (c1 : c ≤ 1) (h : mlC w r c q a b) (h' : mlC w r c q' a' b') : mlC w r c (q + q') (a * a') (b * b') := by
  have r0 := (w.nonneg _).trans h.1
  refine ⟨by rw [map_mul, pow_add]; exact mul_le_mul h.1 h'.1 (w.nonneg _) r0, ?_⟩
  rw [show a * a' - b * b' = a * (a' - b') + (a - b) * b' by ring, pow_add]
  refine absValue_add_le_of_le na ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_mul (h.left na c1) h'.2 (w.nonneg _) r0).trans_eq (by ring)
  · exact (mul_le_mul h.2 h'.1 (w.nonneg _) ((w.nonneg _).trans h.2)).trans_eq (by ring)
theorem mlC.pow (c0 : 0 ≤ c) (c1 : c ≤ 1) (h : mlC w r c q a b) (n : ℕ) : mlC w r c (q * n) (a ^ n) (b ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simpa using c0⟩
  | succ n ih => rw [pow_succ, pow_succ, Nat.mul_succ]; exact ih.mul na c1 h
end
def isNearFormOfDegree {J : Type} (w : J → AbsoluteValue F ℝ) (r c : ℝ) (M : Submodule ℤ F) (q : ℕ) (a : F) : Prop := ∃ s ∈ M ^ q, ∀ j, mlC (w j) r c q a s
variable {J : Type} {w : J → AbsoluteValue F ℝ} (na : ∀ j, IsNonarchimedean (w j)) {r c : ℝ} (r0 : 0 ≤ r) (c0 : 0 ≤ c) (c1 : c ≤ 1) {M : Submodule ℤ F} {q q' : ℕ} {a b : F}
include na
theorem isNearFormOfDegree.add (h : isNearFormOfDegree w r c M q a) (h' : isNearFormOfDegree w r c M q b) : isNearFormOfDegree w r c M q (a + b) :=
  h.elim fun s o => h'.elim fun s' o' => ⟨s + s', add_mem o.1 o'.1, fun j => (o.2 j).add (na j) (o'.2 j)⟩
include c1
theorem isNearFormOfDegree.mul (h : isNearFormOfDegree w r c M q a) (h' : isNearFormOfDegree w r c M q' b) : isNearFormOfDegree w r c M (q + q') (a * b) :=
  h.elim fun s o => h'.elim fun s' o' => ⟨s * s', pow_add M q q' ▸ Submodule.mul_mem_mul o.1 o'.1, fun j => (o.2 j).mul (na j) c1 (o'.2 j)⟩
include c0
include r0
end ProPGrothendieck.CurveTowers.U
