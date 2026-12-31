import GaussianModel.SteinbergRankThree.Shimura.Defs
import GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalNorms
import GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling
import Mathlib.FieldTheory.Galois.Infinite

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives Filter Topology Special
open GaussianFoundations.Ideles (Idele atFin)

variable {Z : Flow} {W : Weil Z} {z : Z} {F : Type} [Field F] [NumberField F]

namespace Special

theorem exists_idele {A : Artin Z F} : z ∈ A.group ↔ ∃ t : Idele F, (z, (t : Ideles.Class F)) ∈ A.rel :=
  A.mem_group.trans QuotientGroup.mk_surjective.exists

theorem group_eq_comap (W : Weil Z) (i : F →+* Qbar) : (W.artin i).group = i.toRatAlgHom.fieldRange.fixingSubgroup.comap W.gal.toMonoidHom := by
  ext; simp [W.mem_group]

end Special

variable [Datum] {h : Addrˣ}

namespace Weil

@[simp] theorem one_mem_pairs : (1, h) ∈ W.pairs ↔ h ∈ Gt := by
  rw [mem_pairs]
  refine ⟨fun ⟨t, r, e⟩ => ?_, fun ⟨δ, e⟩ => ⟨Ideles.diag (Units.map divisionReducedNorm δ), ?_, by simpa using congrArg Units.val e⟩⟩
  · obtain ⟨a, rfl⟩ := (QuotientGroup.eq_one_iff _).1 ((W.artin embE).eq_one r)
    exact mem_Gt_iff_reducedNorm.2 ⟨a, e.symm⟩
  · rw [show (Ideles.diag (Units.map divisionReducedNorm δ) : Ideles.Class E) = 1 from (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩]; exact one_mem _

theorem exists_pair_iff : (∃ h, (z, h) ∈ W.pairs) ↔ z ∈ (W.artin embE).group := by
  simp only [mem_pairs, exists_idele]
  exact ⟨fun ⟨_, t, r, _⟩ => ⟨t, r⟩, fun ⟨t, r⟩ =>
    (unitNrd_surjective (Units.map (Away.proj lam).toMonoidHom t)).imp fun _ e => ⟨t, r, congrArg Units.val e.symm⟩⟩

theorem exists_pair (h) : ∃ z, (z, h) ∈ W.pairs ∧ Z.exp z * modulus h = 1 := by
  obtain ⟨z, r⟩ := (W.artin embE).surjective (Away.idele (unitReducedNorm₂ h))
  refine ⟨z, W.mem_pairs.2 ⟨_, r, by simp⟩, ?_⟩
  rw [Flow.exp, Artin.pos_eq _ r, Ideles.pos_mk, Real.exp_neg, Real.exp_log (Ideles.inorm_pos _)]
  exact inv_mul_cancel₀ (modulus_pos h).ne'

instance normal_group : (W.artin embE).group.Normal where
  conj_mem z m g := W.mem_group.2 fun a => by
    let := embE.toAlgebra
    have e : embE _ = W.gal g⁻¹ (embE a) := (W.gal g⁻¹).restrictNormal_commutes E a
    rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← e, W.mem_group.1 m, e]; simp

theorem iSup_group : ⨆ x : Special, (W.artin x.emb).group = (W.artin embE).group := by
  have : IsAlgClosure ℚ Qbar := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have ind {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) : (W.artin i).group.index = Module.finrank ℚ F := by
    rw [group_eq_comap, Subgroup.index_comap_of_surjective _ W.surjective, ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv.finrank_eq.symm
  have le := le_iSup fun x : Special => (W.artin x.emb).group
  have top : ⨆ x : Special, (W.artin x.emb).group ≤ (W.artin embE).group :=
    iSup_le fun x z m => W.mem_group.2 fun a => x.emb_algebraMap a ▸ W.mem_group.1 m _
  generalize ⨆ x : Special, (W.artin x.emb).group = S at *
  refine top.antisymm (by_contra fun n => ?_)
  have k (x : Special) : (W.artin x.emb).group = S := by
    have := Subgroup.relIndex_mul_index (le x)
    rw [← Subgroup.relIndex_mul_index top, ind, ind, ← Module.finrank_mul_finrank ℚ E x.F, ← mul_assoc, mul_comm, x.finrank] at this
    have := Nat.prime_mul_iff.1 (Nat.eq_of_mul_eq_mul_left Module.finrank_pos this ▸ Nat.prime_three)
    simp only [Subgroup.relIndex_eq_one, n, and_false, false_or] at this
    exact (le x).antisymm this.2
  obtain ⟨x, y, n⟩ := exists_range_ne
  have k := (k x).trans (k y).symm
  rw [group_eq_comap, group_eq_comap] at k
  have k := congrArg IntermediateField.fixedField (Subgroup.comap_injective (f := W.gal.toMonoidHom) W.surjective k)
  rw [InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup] at k
  exact n (congrArg IntermediateField.toSubfield k)

end Weil
end SteinbergRankThree
