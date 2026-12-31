import Mathlib

namespace GaussianFoundations.Laurent.Clifford
variable {Ω V W X : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup X]

variable (Ω) in
structure Solid where
  set : Submodule ℝ (Ω → ℝ)
  mem {f g : Ω → ℝ} : g ∈ set → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ g x) → f ∈ set

def Solid.NormSqMem (S : Solid Ω) (f : Ω → V) : Prop := (fun x => ‖f x‖ ^ 2) ∈ S.set

namespace Solid.NormSqMem
variable {S : Solid Ω} {f g : Ω → V}

theorem of_le (h : S.NormSqMem f) {g : Ω → W} (C : ℝ) (l : ∀ x, ‖g x‖ ≤ C * ‖f x‖) : S.NormSqMem g :=
  S.mem (S.set.smul_mem (C ^ 2) h) (fun _ => sq_nonneg _) fun x => (pow_le_pow_left₀ (norm_nonneg _) (l x) 2).trans_eq (mul_pow ..)

theorem congr (h : S.NormSqMem f) (e : ∀ x, f x = g x) : S.NormSqMem g := funext e ▸ h

theorem norm (h : S.NormSqMem f) : S.NormSqMem fun x => ‖f x‖ := h.of_le 1 (by simp)

theorem neg (h : S.NormSqMem f) : S.NormSqMem fun x => -f x := h.of_le 1 (by simp)

theorem zero : S.NormSqMem fun _ => (0 : V) := S.mem S.set.zero_mem (by simp) (by simp)

theorem add (h : S.NormSqMem f) (k : S.NormSqMem g) : S.NormSqMem fun x => f x + g x :=
  S.mem (S.set.smul_mem 2 (S.set.add_mem h k)) (fun _ => sq_nonneg _) fun _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans add_sq_le

theorem sub (h : S.NormSqMem f) (k : S.NormSqMem g) : S.NormSqMem fun x => f x - g x := (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Ω → V} (h : ∀ i, S.NormSqMem (f i)) : S.NormSqMem fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ k => exact ((h i).add k).congr (by simp)

theorem smul_const [NormedSpace ℝ V] {f : Ω → ℝ} (h : S.NormSqMem f) (v : V) : S.NormSqMem fun x => f x • v := h.of_le ‖v‖ fun _ => by rw [norm_smul, mul_comm]

theorem map [NormedSpace ℝ V] [NormedSpace ℝ W] [FiniteDimensional ℝ V] (h : S.NormSqMem f) (l : V →ₗ[ℝ] W) : S.NormSqMem fun x => l (f x) :=
  h.of_le _ fun _ => l.toContinuousLinearMap.le_opNorm _

end Solid.NormSqMem

variable (Ω) in
structure Mean where
  dom : Solid Ω
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  nonneg {f : Ω → ℝ} : f ∈ dom.set → (∀ x, 0 ≤ f x) → 0 ≤ E f

namespace Mean
variable (M : Mean Ω)

theorem mono {f g : Ω → ℝ} (a : f ∈ M.dom.set) (b : g ∈ M.dom.set) (l : ∀ x, f x ≤ g x) : M.E f ≤ M.E g := by
  simpa using M.nonneg (sub_mem b a) fun x => sub_nonneg.2 (l x)

def null : Solid Ω where
  set := M.dom.set ⊓ LinearMap.ker M.E
  mem h p l :=
    have m := M.dom.mem h.1 p l
    ⟨m, le_antisymm ((M.mono m h.1 l).trans_eq h.2) (M.nonneg m p)⟩

variable {M}

theorem sq_of_null {f : Ω → V} (h : M.null.NormSqMem f) : M.dom.NormSqMem f := h.1

theorem null_of_le {f : Ω → V} {g : Ω → W} (a : M.dom.NormSqMem f) (b : M.null.NormSqMem g) {k : Ω → ℝ} (C : ℝ) (l : ∀ x, |k x| ≤ C * (‖f x‖ * ‖g x‖)) :
    k ∈ M.null.set := by
  have i (t : ℝ) (x) : 2 * t * (‖f x‖ * ‖g x‖) ≤ t ^ 2 * ‖f x‖ ^ 2 + ‖g x‖ ^ 2 := by nlinarith [sq_nonneg (t * ‖f x‖ - ‖g x‖)]
  have d (t : ℝ) := add_mem (M.dom.set.smul_mem (t ^ 2) a) b.1
  have m : (fun x => ‖f x‖ * ‖g x‖) ∈ M.dom.set := M.dom.mem (d (1 / 2)) (fun _ => by positivity) fun x => le_trans (by simp) (i _ x)
  have n : (fun x => ‖f x‖ * ‖g x‖) ∈ M.null.set := by
    refine ⟨m, ?_⟩
    have := discrim_le_zero (a := M.E fun x => ‖f x‖ ^ 2) (b := -2 * M.E fun x => ‖f x‖ * ‖g x‖) (c := 0) fun t => by
      have := M.mono (M.dom.set.smul_mem (2 * t) m) (d t) (i t)
      rw [map_add, map_smul, map_smul, LinearMap.mem_ker.1 b.2, smul_eq_mul, smul_eq_mul] at this
      linarith
    simpa [discrim] using this
  have := M.null.mem (f := k + C • fun x => ‖f x‖ * ‖g x‖) (M.null.set.smul_mem (2 * C) n)
    (fun x => by have := abs_le.1 (l x); simp; linarith) fun x => by have := abs_le.1 (l x); simp; linarith
  simpa using sub_mem this (M.null.set.smul_mem C n)

variable (M) in
def Zero {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Ω → V) : Prop := ∀ l : V →ₗ[ℝ] ℝ, (fun x => l (f x)) ∈ M.null.set

namespace Zero
section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {f g : Ω → V}

theorem congr (h : M.Zero f) (e : ∀ x, f x = g x) : M.Zero g := funext e ▸ h

theorem add (h : M.Zero f) (k : M.Zero g) : M.Zero fun x => f x + g x := fun l => by simp only [map_add]; exact add_mem (h l) (k l)

theorem sub (h : M.Zero f) (k : M.Zero g) : M.Zero fun x => f x - g x := fun l => by simp only [map_sub]; exact sub_mem (h l) (k l)

end

theorem of_le [NormedSpace ℝ X] [FiniteDimensional ℝ X] {f : Ω → V} {g : Ω → W} (a : M.dom.NormSqMem f) (b : M.null.NormSqMem g) {k : Ω → X} (C : ℝ)
    (h : ∀ x, ‖k x‖ ≤ C * (‖f x‖ * ‖g x‖)) : M.Zero k := fun l =>
  null_of_le a b (‖l.toContinuousLinearMap‖ * C) fun x => (l.toContinuousLinearMap.le_opNorm_of_le (h x)).trans_eq (mul_assoc ..).symm

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {f g f' g' : Ω → A}

theorem mul_right (a : M.dom.NormSqMem f) (b : M.null.NormSqMem g) : M.Zero fun x => f x * g x := of_le a b 1 fun _ => by simpa using norm_mul_le ..

theorem mul_left (a : M.null.NormSqMem f) (b : M.dom.NormSqMem g) : M.Zero fun x => f x * g x := of_le b a 1 fun _ => (norm_mul_le ..).trans_eq (by ring)

end Zero

end Mean
end GaussianFoundations.Laurent.Clifford
