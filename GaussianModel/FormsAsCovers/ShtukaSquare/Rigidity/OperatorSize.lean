import GaussianModel.QuaternionForms.Length.Gauge

noncomputable section
namespace FormsAsCovers.Blur.Rigid
open QuaternionForms Finset
open scoped ENNReal Pointwise

structure Size (R : Type) [Ring R] where
  of : R → ℝ≥0∞
  zero : of 0 = 0
  add_le (a b) : of (a + b) ≤ of a + of b
  mul_le_left (a b) : of (a * b) ≤ of a
  mul_le_right (a b) : of (a * b) ≤ of b

variable {R Λ M ι : Type} [Ring R] [Ring Λ] [AddCommGroup M] [Module Λ M] [Module R M] [SMulCommClass R Λ M]

namespace Size
instance : CoeFun (Size R) fun _ => R → ℝ≥0∞ := ⟨of⟩
attribute [simp] zero
variable (r : Size R)

def sum (s : Finset ι) (r : ι → Size R) : Size R where
  of a := ∑ i ∈ s, r i a
  zero := by simp
  add_le _ _ := (sum_le_sum fun i _ => (r i).add_le ..).trans_eq sum_add_distrib
  mul_le_left _ _ := sum_le_sum fun i _ => (r i).mul_le_left ..
  mul_le_right _ _ := sum_le_sum fun i _ => (r i).mul_le_right ..

@[simp] theorem sum_of (s : Finset ι) (r : ι → Size R) (a) : sum s r a = ∑ i ∈ s, r i a := rfl

end Size

variable (G : Gauge Λ) {V V' : Submodule Λ M}

variable (R) in
def Stable (V : Submodule Λ M) : Prop := ∀ a : R, a • V ≤ V

theorem Stable.inf (h : Stable R V) (k : Stable R V') : Stable R (V ⊓ V') := fun a =>
  le_inf ((Submodule.map_mono inf_le_left).trans (h a)) ((Submodule.map_mono inf_le_right).trans (k a))

theorem Stable.sup (h : Stable R V) (k : Stable R V') : Stable R (V ⊔ V') := fun a => (Submodule.smul_sup' ..).trans_le (sup_le_sup (h a) (k a))

def Size.quot (h : Stable R V) (k : Stable R V') : Size R where
  of a := G (a • V) V'
  zero := G.eq_zero (by rintro _ ⟨m, -, rfl⟩; simp)
  add_le a b := (G.mono_left <| by
    rintro _ ⟨m, h, rfl⟩; exact Submodule.mem_sup.2 ⟨a • m, ⟨m, h, rfl⟩, b • m, ⟨m, h, rfl⟩, (add_smul ..).symm⟩).trans (G.sup_le_add (a • V) (b • V) V')
  mul_le_left a b := G.mono_left ((mul_smul ..).trans_le (Submodule.map_mono (h b)))
  mul_le_right a b := (G.mono (mul_smul ..).le (k a)).trans (G.map_le ..)

@[simp] theorem Size.quot_of (h : Stable R V) (k : Stable R V') (a) : Size.quot G h k a = G (a • V) V' := rfl

def Size.image (M : Type) [AddCommGroup M] [Module Λ M] [Module R M] [SMulCommClass R Λ M] : Size R :=
  .quot G (V := (⊤ : Submodule Λ M)) (V' := ⊥) (fun _ => le_top) fun _ => by simp

variable (R Λ M) in
structure Flag where
  m : ℕ
  V : ℕ → Submodule Λ M
  anti : Antitone V
  top : V 0 = ⊤
  bot : V m = ⊥
  stable (l) : Stable R (V l)

namespace Flag
variable (A B : Flag R Λ M) (a : R)

def size : Size R := .sum (range A.m) fun l => .quot G (A.stable l) (A.stable (l + 1))

def both : Size R := .sum (range A.m) fun l => .sum (range B.m) fun k =>
  .quot G ((A.stable l).inf (B.stable k)) (((A.stable (l + 1)).inf (B.stable k)).sup ((A.stable l).inf (B.stable (k + 1))))

theorem size_le : A.size G a ≤ Size.image G M a := by
  have := G.sum_chain (X := fun l => a • A.V l) (fun _ _ l => Submodule.map_mono (A.anti l)) A.m
  simp only [A.top, A.bot, Submodule.smul_bot'] at this
  exact (sum_le_sum fun l _ => G.anti_right (A.stable _ a)).trans_eq this

variable {G} (fin : G (⊤ : Submodule Λ M) ⊥ ≠ ∞)
include fin

end Flag
end FormsAsCovers.Blur.Rigid
