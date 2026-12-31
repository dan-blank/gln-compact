import GaussianModel.FormsAsCovers.Period.Shtukas
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeLimits

noncomputable section

namespace FormsAsCovers.Cover.Thick
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Filter Topology
open FormsAsCovers.Period (total)

variable {P : Type} {d : ℕ} [Meets d P] {J V u : P → ℝ} {x y : Graph.Cycle P}

variable (P) in
def null : Ideal (Graph.Cycle P) where
  carrier := {x | ∀ y, deg (x * y) = 0}
  zero_mem' := by simp
  add_mem' a b y := by simp [add_mul, a y, b y]
  smul_mem' c x a y := by rw [smul_eq_mul, mul_comm c, mul_assoc, a]

theorem flat_null {D : P → ℝ} (div : IsDivisor D) (pos : 0 ≤ D) (a : IsDivisor u) : (total P).FlatOn {p | 0 < D p} u → cl D * cl u ∈ null P := by
  have key {u x} (a : IsDivisor u) (n : Nef x) : (total P).ConvexOn {p | 0 < D p} u → 0 ≤ deg (cl D * cl u * x) := fun ⟨v, (c : IsConvex v), e⟩ => by
    have := cl_mul_cl div (a.sub c.isDivisor) fun p => (pos p).eq_or_lt.imp Eq.symm fun l => sub_eq_zero.2 (e l)
    rw [cl_sub, mul_sub, sub_eq_zero] at this
    rw [this, mul_assoc]; exact (n.cons c).nonneg div pos
  exact fun h => eq_zero_of_nef deg fun x n => le_antisymm (by simpa using key (u := -u) a.neg n h.2) (key a n h.1)

variable (J V) in
structure IsBox : Prop where
  div : IsDivisor J ∧ IsDivisor V
  nonneg : 0 ≤ J ∧ 0 ≤ V
  flat : (total P).FlatOn {p | 0 < (J ⊓ V) p} J ∧ (total P).FlatOn {p | 0 < (J ⊓ V) p} V

local notation "π" => Ideal.Quotient.mk (null P)

theorem IsBox.rules (h : IsBox J V) : π (cl (J ⊓ V)) * π (cl J) = 0 ∧ π (cl (J ⊓ V)) * π (cl V) = 0 ∧ π (cl (J ⊓ V)) ^ 2 = -(π (cl J) * π (cl V)) := by
  have div : IsDivisor (J ⊓ V) := h.div.1.min h.div.2
  have a := Ideal.Quotient.eq_zero_iff_mem.2 (flat_null div (le_inf_iff.2 h.nonneg) h.div.1 h.flat.1)
  have b := Ideal.Quotient.eq_zero_iff_mem.2 (flat_null div (le_inf_iff.2 h.nonneg) h.div.2 h.flat.2)
  have c := congrArg π (cl_mul_cl (h.div.1.sub div) (h.div.2.sub div) fun p => by simp [sub_eq_zero, le_total])
  simp only [cl_sub, map_mul, map_sub, map_zero] at a b c
  exact ⟨a, b, by linear_combination a + b + c⟩

end FormsAsCovers.Cover.Thick
