import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.BoundedMaps
import GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop Divisible)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Limit (Scaled)
variable [SteinbergRankThree.Datum] {I : Type} {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {a b : I → Bop K} {S : Set Site} {r : ℝ}

class IsScaled (V : ValuedPow 𝒰 1 K) : Prop where
  out : Scaled V

variable (𝒰) in
@[fun_prop] structure Limited (a : I → Bop K) : Prop where
  sites : ∃ S : Set Site, S.Countable ∧ ∀ i, (a i).On S
  le : ∃ C, ∀ᶠ i in 𝒰, ‖a i‖ ≤ C

namespace Limited

@[fun_prop] theorem const (c : Bop K) : Limited 𝒰 fun _ => c := ⟨c.exists_on.imp fun _ h => ⟨h.1, fun _ => h.2⟩, ‖c‖, by simp⟩

theorem map₂ {f : Bop K → Bop K → Bop K} (φ : ℝ → ℝ → ℝ) (o : ∀ {S x y}, x.On S → y.On S → (f x y).On S)
    (l : ∀ {x y C D}, ‖x‖ ≤ C → ‖y‖ ≤ D → ‖f x y‖ ≤ φ C D) : Limited 𝒰 a → Limited 𝒰 b → Limited 𝒰 fun i => f (a i) (b i)
  | ⟨⟨S, s, h⟩, _, p⟩, ⟨⟨T, t, k⟩, _, q⟩ =>
    ⟨⟨S ∪ T, s.union t, fun i => o ((h i).mono (by simp)) ((k i).mono (by simp))⟩, _, by filter_upwards [p, q] with _ using l⟩

@[fun_prop] theorem add (h : Limited 𝒰 a) (k : Limited 𝒰 b) : Limited 𝒰 fun i => a i + b i := map₂ (· + ·) .add norm_add_le_of_le h k
@[fun_prop] protected theorem sub (h : Limited 𝒰 a) (k : Limited 𝒰 b) : Limited 𝒰 fun i => a i - b i := map₂ (· + ·) .sub norm_sub_le_of_le h k
@[fun_prop] theorem mul (h : Limited 𝒰 a) (k : Limited 𝒰 b) : Limited 𝒰 fun i => a i * b i := map₂ (· * ·) .mul norm_mul_le_of_le h k
@[fun_prop] theorem neg (h : Limited 𝒰 a) : Limited 𝒰 fun i => -a i := by simpa using (const 0).sub h

@[fun_prop] theorem sum {α : Type*} (s : Finset α) {a : α → I → Bop K} (h : ∀ j ∈ s, Limited 𝒰 (a j)) : Limited 𝒰 fun i => ∑ j ∈ s, a j i := by
  simpa only [Finset.sum_fn] using Finset.sum_induction a (Limited 𝒰) (fun _ _ => add) (const 0) h

@[fun_prop] protected theorem perm (g : Equiv.Perm Site) (h : Limited 𝒰 a) : Limited 𝒰 fun i => g • a i :=
  let ⟨_, s, o⟩ := h.sites; ⟨⟨_, s.image g, fun i => (o i).perm g⟩, by simpa using h.le⟩

theorem exists_le (h : Limited 𝒰 a) : ∃ t : ℝ, ∀ᶠ i in 𝒰, Bop.Deep t (a i) :=
  let ⟨C, l⟩ := h.le; let ⟨t, e⟩ := Bop.exists_rpow (lt_max_of_lt_right one_pos : 0 < max C 1); ⟨t, l.mono fun _ l => (le_max_of_le_left l).trans (by rw [e])⟩

theorem tame (h : Limited 𝒰 a) : Tame 𝒰 (fun _ => 1) fun i => Bop.val (a i) :=
  let ⟨_, s, o⟩ := h.sites; let ⟨t, l⟩ := h.exists_le; .of_on (t := t) s o (l.mono fun _ l => by rw [mul_one]; exact Bop.norm_le_iff.1 l)

end Limited

variable (V : ValuedPow 𝒰 1 K)

open Classical in
def limitBoundedOperator (a : I → Bop K) : Bop V.K := if h : Limited 𝒰 a ∧ ∃ b, Tends V (fun i => Bop.val (a i)) (Bop.val b) then h.2.choose else 0

variable [v : IsScaled V]

theorem Limited.tends (h : Limited 𝒰 a) : Tends V (fun i => Bop.val (a i)) (Bop.val (limitBoundedOperator V a)) := by
  obtain ⟨b, t⟩ := h.tame.exists_tends v.1
  have k : ∃ b, Tends V (fun i => Bop.val (a i)) (Bop.val b) := ⟨.mk b (t.exists_le v.1), t⟩
  rw [limitBoundedOperator, dite_eq_left ⟨h, k⟩]; exact k.choose_spec

variable {V} in
theorem Tends.limitBoundedOperator_eq {c} (t : Tends V (fun i => Bop.val (a i)) (Bop.val c)) (h : Limited 𝒰 a := by fun_prop) : limitBoundedOperator V a = c :=
  Bop.ext ((h.tends V).unique t (by simp))

@[simp] theorem limitBoundedOperator_zero : limitBoundedOperator V (fun _ => 0) = 0 := Tends.zero.limitBoundedOperator_eq
@[simp] theorem limitBoundedOperator_one : limitBoundedOperator V (fun _ => 1) = 1 := Tends.one.limitBoundedOperator_eq

end SteinbergForms.Filling
