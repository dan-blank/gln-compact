import GaussianModel.Foundations.Existence.Flags.Basic

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
open scoped symmDiff Classical
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {y y' z z' w : Flag α} {a b c s t : ℝ} {f g : Op α}

instance : Monoid (Op α) where
  one := ⟨fun A => A, rfl, fun _ _ => le_rfl⟩
  mul f g := ⟨fun A => f (g A), by simp, fun _ _ => (f.exc_le ..).trans (g.exc_le ..)⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem Op.mul_apply (f g : Op α) (A) : (f * g) A = f (g A) := rfl
@[simp] theorem Op.one_apply (A) : (1 : Op α) A = A := rfl

theorem Op.rk_eq (h : f ⊤ = ⊤) (A) : rk (f A) = rk A := (f.rk_le A).antisymm (by have := f.exc_le ⊤ A; simp only [h, excess_of_ge₂ le_top] at this; linarith)

def Op.toMap (f : Op α) (h : f ⊤ = ⊤) : Map α α := .ofRk f (fun _ _ => f.mono) h (f.rk_eq h)

@[simp] theorem Op.toMap_apply (h A) : f.toMap h A = f A := rfl

theorem push_def (f : Op α) (y t) : push f y t = if t ≤ 0 ∧ f ⊤ ≠ ⊤ then ⊤ else f (y t) := rfl

@[simp] theorem push_apply (p : 0 < t) : push f y t = f (y t) := by simp [push_def, p.not_ge]

theorem push_nonneg (f : Op α) (h : 0 ≤ y) : 0 ≤ push f y := const_le_iff.2 (by simp [push_def, step_eq_top h])

@[gcongr] theorem push_mono (f : Op α) (h : y ≤ z) : push f y ≤ push f z := le_def.2 fun t => by simp only [push_def]; split_ifs; exacts [le_rfl, f.mono (h t)]

theorem lawSupportedIn_push (f : Op α) (h : y.LawSupportedIn (Icc 0 b)) (p : 0 ≤ b) : (push f y).LawSupportedIn (Icc 0 b) :=
  lawSupportedIn_Icc_iff₃.2 ⟨push_nonneg f (lawSupportedIn_Icc_iff₃.1 h).1, le_const_iff.2 fun t l => by simp [p.trans_lt l, (lawSupportedIn_Icc_iff.1 h).2 t l]⟩

@[simp] theorem push_one (y : Flag α) : push 1 y = y := by ext1; simp [push_def]

@[simp] theorem push_ind (f : Op α) (A) : push f (ind A) = ind (f A) :=
  ext_pos (push_nonneg f (weight_nonneg (.ind A))) (weight_nonneg (.ind _)) fun t p => by simp [p, ind_apply, p.not_ge, apply_ite f]

theorem in_push {P : α → Prop} (top : P ⊤) (h : ∀ t, P (f (y t))) (t) : P (push f y t) := by rw [push_def]; split_ifs; exacts [top, h t]

theorem dist_push_le (f : Op α) (y z) : dist (push f y) (push f z) ≤ dist y z :=
  (integrates_dist ..).le (integrates_dist ..) fun t => by simp only [push_def]; split_ifs; exacts [by simp, f.dist_le ..]

@[fun_prop] theorem continuous_push (f : Op α) : Continuous (push f) := (LipschitzWith.mk_one (dist_push_le f)).continuous

variable {L L' : Lin} {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {V V' : Set T} {S : Set Site}

section
variable [Ranked L] [Ranked L'] (u : Label L T) {X Y : L.Sub Unit}

theorem cut_apply (V X) : cut u V X = (X ⊔ u Vᶜ) ⊓ u V := rfl
@[simp] theorem cut_top (V) : cut u V ⊤ = u V := by simp [cut_apply]
@[simp] theorem cut_univ : cut u univ = 1 := Op.ext (funext fun X => by simp [cut_apply])
variable (h : MeasurableSet V) (h' : MeasurableSet V')
include h

include h'

end

variable [Tensor L] {u : Label L T} {X Y : L.Sub Unit} {y z w : RankOneConstantFlag L}

variable (h : MeasurableSet V) (h' : MeasurableSet V') (o : u.In (On S))
include h o

include h'

end GaussianFoundations.Existence.Flags
