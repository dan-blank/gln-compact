import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f44
variable {x : LocalCorrespondence.LF} {n : ℕ}
abbrev O (x : LocalCorrespondence.LF) := x.v.adicCompletionIntegers x.F
abbrev G (x : LocalCorrespondence.LF) (n : ℕ) := GL (Fin n) x.K

def IsBlockTriangularModMaximalIdeal (i : ℕ) (M : Matrix (Fin n) (Fin n) x.K) : Prop :=
  (∀ p q, Valued.v (M p q) ≤ 1) ∧ ∀ p q : Fin n, i ≤ p.val → q.val < i → Valued.v (M p q) < 1

theorem lt_le {a b : WithZero (Multiplicative ℤ)} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  (mul_le_of_le_one_right' hb).trans_lt ha

theorem le_lt {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  (mul_le_of_le_one_left' ha).trans_lt hb

theorem IsBlockTriangularModMaximalIdeal.one (i : ℕ) : IsBlockTriangularModMaximalIdeal (x := x) (n := n) i 1 := by
  refine ⟨fun p q => ?_, fun p q hp hq => ?_⟩
  · rw [one_apply]; split_ifs <;> simp
  · rw [one_apply_ne (by rintro rfl; omega)]; simp

theorem IsBlockTriangularModMaximalIdeal.add {i : ℕ} {M N : Matrix (Fin n) (Fin n) x.K} (h : IsBlockTriangularModMaximalIdeal i M) (h' : IsBlockTriangularModMaximalIdeal i N) : IsBlockTriangularModMaximalIdeal i (M + N) :=
  ⟨fun p q => Valuation.map_add_le _ (h.1 p q) (h'.1 p q),
    fun p q hp hq => Valuation.map_add_lt _ (h.2 p q hp hq) (h'.2 p q hp hq)⟩

theorem IsBlockTriangularModMaximalIdeal.mul {i : ℕ} {M N : Matrix (Fin n) (Fin n) x.K} (h : IsBlockTriangularModMaximalIdeal i M) (h' : IsBlockTriangularModMaximalIdeal i N) : IsBlockTriangularModMaximalIdeal i (M * N) := by
  refine ⟨fun p q => ?_, fun p q hp hq => ?_⟩
  · rw [mul_apply]
    exact Valuation.map_sum_le _ fun r _ => by rw [map_mul]; exact mul_le_one' (h.1 p r) (h'.1 r q)
  · rw [mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun r _ => ?_
    rw [map_mul]
    rcases lt_or_ge r.val i with hr | hr
    · exact lt_le (h.2 p r hp hr) (h'.1 r q)
    · exact le_lt (h.1 p r) (h'.2 r q hr hq)

end ArtinGaloisProofs.f44
