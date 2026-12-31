import Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace CyclicBaseChange.J
namespace SolubleFieldApproximation

def IsFourMulMaximalIdealMultiple (P : Ideal Zb) (δ x : Qb) : Prop := ∃ a ∈ P, ∃ b : Zb, b ∉ P ∧ (b : Qb) * x = 4 * a * δ

lemma cm (x y : Zb) : ((x * y : Zb) : Qb) = x * y := rfl
lemma ca (x y : Zb) : ((x + y : Zb) : Qb) = x + y := rfl

lemma IsFourMulMaximalIdealMultiple.add {P : Ideal Zb} [hP : P.IsPrime] {δ x y : Qb} (h1 : IsFourMulMaximalIdealMultiple P δ x) (h2 : IsFourMulMaximalIdealMultiple P δ y) : IsFourMulMaximalIdealMultiple P δ (x + y) := by
  obtain ⟨a, ha, b, hb, e⟩ := h1
  obtain ⟨a', ha', b', hb', e'⟩ := h2
  refine ⟨a * b' + a' * b, P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ ha'), b * b',
    fun m => (hP.mem_or_mem m).elim hb hb', ?_⟩
  rw [ca, cm, cm, cm]
  linear_combination (b' : Qb) * e + (b : Qb) * e'

lemma IsFourMulMaximalIdealMultiple.zero {P : Ideal Zb} [hP : P.IsPrime] {δ : Qb} : IsFourMulMaximalIdealMultiple P δ 0 :=
  ⟨0, P.zero_mem, 1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp⟩

lemma IsFourMulMaximalIdealMultiple.sum {ι : Type} {P : Ideal Zb} [hP : P.IsPrime] {δ : Qb} (T : Finset ι) (f : ι → Qb)
    (h : ∀ i ∈ T, IsFourMulMaximalIdealMultiple P δ (f i)) : IsFourMulMaximalIdealMultiple P δ (∑ i ∈ T, f i) :=
  Finset.sum_induction f (IsFourMulMaximalIdealMultiple P δ) (fun _ _ => IsFourMulMaximalIdealMultiple.add) IsFourMulMaximalIdealMultiple.zero h

end SolubleFieldApproximation

end CyclicBaseChange.J

end
end
