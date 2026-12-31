import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.SO.C Multiplicative Subgroup
theorem transfer_toAdd_eq_finsum {G A : Type} [Group G] [AddCommGroup A] {O : Subgroup G} [O.FiniteIndex] (m : O →* Multiplicative A) {g : G} (h : ∀ x, x⁻¹ * g * x ∈ O) : (m.transfer g).toAdd = ∑ᶠ q : G ⧸ O, (m ⟨_, h q.out⟩).toAdd := by
  let _ := O.fintypeQuotientOfFiniteIndex
  rw [m.transfer_def ⟨_, isComplement_range_left Quotient.out_eq'⟩, leftTransversals.diff, finsum_eq_sum_of_fintype, toAdd_prod]
  refine Finset.sum_congr rfl fun q _ => congrArg (fun z => (m z).toAdd) (Subtype.ext ?_)
  have : g⁻¹ • q = q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.2 (by simpa using h x)
  simp only [smul_apply_eq_smul_apply_inv_smul, this, IsComplement.leftQuotientEquiv_apply Quotient.out_eq', smul_eq_mul, mul_assoc]
end ProPGrothendieck.SO.U
