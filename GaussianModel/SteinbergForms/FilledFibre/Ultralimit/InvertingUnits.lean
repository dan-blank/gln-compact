import GaussianModel.SteinbergForms.FilledFibre.Forms.Basic
import GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure

noncomputable section
namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {u : Bop K}

omit [Datum] in
theorem lattice_mul_unit (h : u.lattice = ball 0) (a : Bop K) : (a * u).lattice = a.lattice := by rw [lattice_mul, h]; rfl

theorem norm_eq_of_lattice {a b : Bop K} (h : a.lattice = b.lattice) : ‖a‖ = ‖b‖ :=
  le_antisymm (norm_le_of_forall (norm_nonneg _) fun _ l => h.trans_le (norm_le_iff.1 l.le))
    (norm_le_of_forall (norm_nonneg _) fun _ l => h.ge.trans (norm_le_iff.1 l.le))

end SteinbergRankThree.Bop

namespace SteinbergForms.Filling.Forms
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] (Y : Forms n K) {D E : Divisor n} {a b p q : Y.Pt → Bop K} {S : Set Site}

structure Unital (p : Y.Pt → Bop K) : Prop where
  mem : p ∈ Y.forms 0
  unit : ∀ᶠ y in Y.large, (p y).lattice = ball 0

structure Ore : Prop where
  out {D : Divisor n} {p q : Y.Pt → Bop K} : Y.Unital p → q ∈ Y.forms D → ∃ u, Y.Unital u ∧ ∃ w ∈ Y.forms D, p * w =ᶠ[Y.large] q * u
  common {p : ℕ → Y.Pt → Bop K} : (∀ j, Y.Unital (p j)) → ∃ u, Y.Unital u ∧ ∀ j, ∃ w ∈ Y.forms 0, p j * w =ᶠ[Y.large] u

structure IsFraction (D : Divisor n) (a : Y.Pt → Bop K) : Prop where
  sites : ∃ S : Set Site, S.Countable ∧ ∀ y, (a y).On S
  out : ∃ p, Y.Unital p ∧ ∃ q ∈ Y.forms D, a * p =ᶠ[Y.large] q

variable {Y}

namespace Unital

protected theorem one : Y.Unital 1 := ⟨Y.const_mem 1, by simp⟩

protected theorem mul (h : Y.Unital p) (k : Y.Unital q) : Y.Unital (p * q) :=
  ⟨Y.mul_mem' h.mem k.mem, by filter_upwards [h.unit, k.unit] with y h k using (Bop.lattice_mul_unit k _).trans h⟩

protected theorem perm (h : Y.Unital p) (g : Equiv.Perm Site) : Y.Unital (g • p) := ⟨Y.perm_mem g h.mem, h.unit.mono fun _ h => by simp [h]⟩

theorem lattice_eq (h : Y.Unital p) (e : a * p =ᶠ[Y.large] q) : ∀ᶠ y in Y.large, (a y).lattice = (q y).lattice := by
  filter_upwards [h.unit, e] with y h e using e ▸ (Bop.lattice_mul_unit h _).symm

end Unital

theorem isFraction (h : a ∈ Y.forms D) : Y.IsFraction D a := ⟨Y.exists_on h, 1, .one, a, h, by simp⟩

namespace IsFraction

protected theorem perm (h : Y.IsFraction D a) (g : Equiv.Perm Site) : Y.IsFraction D (g • a) :=
  let ⟨⟨_, s, o⟩, _, u, _, m, e⟩ := h
  ⟨⟨_, s.image g, fun y => (o y).perm g⟩, _, u.perm g, _, Y.perm_mem g m, e.mono fun _ e => by simpa using congr(g • $e)⟩

protected theorem neg (h : Y.IsFraction D a) : Y.IsFraction D (-a) :=
  let ⟨⟨_, s, o⟩, _, u, _, m, e⟩ := h; ⟨⟨_, s, fun y => (o y).neg⟩, _, u, _, neg_mem m, e.mono fun _ e => by simpa using e⟩

protected theorem add (o : Y.Ore) : Y.IsFraction D a → Y.IsFraction D b → Y.IsFraction D (a + b)
  | ⟨⟨_, s, x⟩, p, h, q, m, e⟩, ⟨⟨_, s', x'⟩, p', h', q', m', e'⟩ => by
    obtain ⟨u, k, w, l, f⟩ := o.out h h'.mem
    refine ⟨⟨_, s.union s', fun y => ((x y).mono (by simp)).add ((x' y).mono (by simp))⟩, _, h'.mul k, q * w + q' * u,
      add_mem (Y.mul_mem' m l) (Y.mul_mem' m' k.mem), ?_⟩
    filter_upwards [e, e', f] with y e e' f
    simp only [Pi.mul_apply, Pi.add_apply, ← e, ← e', add_mul, mul_assoc] at f ⊢; rw [f]

protected theorem mul (o : Y.Ore) : Y.IsFraction D a → Y.IsFraction E b → Y.IsFraction (D + E) (a * b)
  | ⟨⟨_, s, x⟩, p, h, q, m, e⟩, ⟨⟨_, s', x'⟩, p', h', q', m', e'⟩ => by
    obtain ⟨u, k, w, l, f⟩ := o.out h m'
    refine ⟨⟨_, s.union s', fun y => ((x y).mono (by simp)).mul ((x' y).mono (by simp))⟩, _, h'.mul k, q * w, Y.mul_mem m l, ?_⟩
    filter_upwards [e, e', f] with y e e' f
    simp only [Pi.mul_apply, ← e, ← e', mul_assoc] at f ⊢; rw [f]

end IsFraction

namespace Ore
variable (o : Y.Ore)
include o

abbrev forms : Forms n K := { Y with
  forms D := { carrier := {a | Y.IsFraction D a}, zero_mem' := isFraction (zero_mem _), add_mem' := .add o, neg_mem' := .neg }
  forms_mono := fun _ _ l _ ⟨s, p, u, q, m, e⟩ => ⟨s, p, u, q, Y.forms_mono l m, e⟩
  const_mem c := isFraction (Y.const_mem c)
  mul_mem := IsFraction.mul o
  perm_mem g h := IsFraction.perm h g
  exists_on h := IsFraction.sites h
  bounded := fun ⟨_, _, u, _, m, e⟩ => (Y.bounded m).imp fun _ l => by
    filter_upwards [l, u.lattice_eq e] with y l e using Bop.norm_eq_of_lattice e ▸ l }

end Ore
end SteinbergForms.Filling.Forms
