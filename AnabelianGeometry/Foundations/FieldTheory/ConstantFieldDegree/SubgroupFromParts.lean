import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupStatement
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Arithmetic

noncomputable section

namespace PadicSections
namespace G

theorem constant_field_degree_on_fixingSubgroup (hL : FrobeniusPowerLifts) (hLim : ProfiniteDegreeOfLevels) (hK : AbsoluteGaloisCompact) {p : ℕ} [Fact p.Prime]
    {E : Type} [Field E] [CharP E p] (M : IntermediateField E (HE.Cl E)) (d0 : ℕ)
    (hd : ∀ c : HE.Cl E, (c ∈ M ∧ c ∈ HE.kSet (K := E) p) ↔ c ^ (p ^ d0) = c) (b : ProfiniteInteger)
    (hb : ∀ n : ℕ+, ∃ x : ℕ, (b.1 n).val = (d0 * x) % n) :
    ∃ g ∈ M.fixingSubgroup, HE.CDegIs p g b := by
  refine hLim hK p E M b fun n => ?_
  obtain ⟨x, hx⟩ := hb n
  refine hL p E M (n : ℕ) (b.1 n).val n.2 fun c hcM hcn => ?_
  have h0 : c ^ (p ^ d0) = c := (hd c).mp ⟨hcM, n, n.2, hcn⟩
  rw [hx, ← pow_pow_eq_pow_pow_mod₃ hcn, pow_pow_mul_eq_self₃ h0]

end G
end PadicSections

end
