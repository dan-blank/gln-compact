import ForMathlib.Representation.Character
later_mathlib

open Finset Module MulAction Subgroup
open scoped BigOperators Classical Pointwise

variable {G : Type*} [Group G]

section Burnside

variable [Fintype G]

noncomputable def Subgroup.mark (T U : Subgroup G) : ℤ :=
  Nat.card {x : G ⧸ T | U ≤ stabilizer G x}

theorem Subgroup.card_mul_mark (T U : Subgroup G) :
    Nat.card T * T.mark U = #{x : G | U ≤ MulAut.conj x • T} := by
  have conjugate (x : G) : stabilizer G (x : G ⧸ T) = MulAut.conj x • T := by
    simpa using! stabilizer_smul_eq_stabilizer_map_conj x ((1 : G) : G ⧸ T)
  rw [mark, ← Nat.cast_mul, ← QuotientGroup.card_preimage_mk]
  simp [conjugate, Fintype.card_subtype]

theorem Subgroup.mark_zpowers (T : Subgroup G) (g : G) :
    T.mark (zpowers g) = T.inducedClassFun 1 g := by
  have count := congrArg (Int.cast (R := ℂ)) (T.card_mul_mark (zpowers g))
  rw [inducedClassFun, eq_inv_mul_iff_mul_eq₀ (by simp)]
  simpa [mem_pointwise_smul_iff_inv_smul_mem] using count

structure DressCongruences (f : Subgroup G → ℤ) : Prop where
  conj_eq (x : G) (U : Subgroup G) : f (MulAut.conj x • U) = f U
  dvd_sum (U : Subgroup G) :
    (Nat.card (normalizer (U : Set G)) : ℤ) ∣ ∑ n : normalizer (U : Set G), f (U ⊔ zpowers n)

theorem Subgroup.dressCongruences_mark (T : Subgroup G) : DressCongruences T.mark := by
  have fixes (x : G) (U : Subgroup G) (y : G ⧸ T) :
      U ≤ stabilizer G y ↔ MulAut.conj x • U ≤ stabilizer G (x • y) := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact pointwise_smul_le_pointwise_smul_iff.symm
  refine ⟨fun x U => ?_, fun U => ?_⟩
  · exact congrArg Nat.cast (Nat.card_congr ((toPerm x).subtypeEquiv (fixes x U))).symm
  let N := normalizer (U : Set G)
  let X : SubMulAction N (G ⧸ T) := ⟨{y | U ≤ stabilizer G y}, fun n y mem =>
    (mem_normalizer_iff_map_conj_eq.1 n.2).ge.trans ((fixes n U y).1 mem)⟩
  have mark_eq (n : N) : T.mark (U ⊔ zpowers n) = Fintype.card (fixedBy X n) := by
    rw [mark, ← Nat.card_eq_fintype_card, ← Nat.card_image_of_injective Subtype.val_injective]
    congr! 3
    ext y
    simp [show y ∈ X ↔ U ≤ stabilizer G y from .rfl, and_comm, Subtype.ext_iff, Subgroup.smul_def]
  rw [sum_congr rfl fun n _ => mark_eq n, Nat.card_eq_fintype_card]
  exact_mod_cast Dvd.intro_left _ (sum_card_fixedBy_eq_card_orbits_mul_card_group N X).symm

variable {f : Subgroup G → ℤ} (hf : DressCongruences f)
include hf

theorem DressCongruences.mark_dvd {T : Subgroup G} (vanishes : ∀ U > T, f U = 0) :
    T.mark T ∣ f T := by
  let N := normalizer (T : Set G)
  have index : T.mark T = (T.subgroupOf N).index := congrArg _ <| Nat.card_congr <|
    (Equiv.subtypeEquivRight fun _ => by simp [SetLike.le_def]).trans
      (Sylow.fixedPointsMulLeftCosetsEquivQuotient T)
  have term (n : G) : f (T ⊔ zpowers n) = if n ∈ T then f T else 0 := by
    split_ifs with mem
    · rw [sup_of_le_left (zpowers_le.2 mem)]
    · exact vanishes _ (by simpa)
  refine Int.dvd_of_mul_dvd_mul_left (a := Nat.card (T.subgroupOf N)) (by simp) ?_
  calc Nat.card (T.subgroupOf N) * T.mark T = Nat.card N := by
        rw [index, ← Nat.cast_mul, card_mul_index]
    _ ∣ ∑ n : N, f (T ⊔ zpowers n) := hf.dvd_sum T
    _ = Nat.card (T.subgroupOf N) * f T := by
        simp [term, sum_ite, Fintype.card_subtype, mem_subgroupOf]

theorem DressCongruences.mem_closure_mark {S : Set (Subgroup G)} (lower : IsLowerSet S)
    (support : ∀ U ∉ S, f U = 0) : f ∈ AddSubgroup.closure (mark '' S) := by
  induction S using WellFoundedLT.induction generalizing f with | ind S ih =>
  obtain rfl | nonempty := S.eq_empty_or_nonempty
  · simpa [funext_iff] using support
  obtain ⟨T, maximal⟩ := S.toFinite.exists_maximal nonempty
  let m := f T / T.mark T
  have top : m * T.mark T = f T :=
    Int.ediv_mul_cancel (hf.mark_dvd fun U lt => support U (maximal.not_prop_of_gt lt))
  have congruences : DressCongruences (f - m • T.mark) :=
    ⟨by simp [hf.conj_eq, T.dressCongruences_mark.conj_eq], fun U => by
      simpa [← mul_sum] using (hf.dvd_sum U).sub ((T.dressCongruences_mark.dvd_sum U).mul_left m)⟩
  have outside (U) (notMem : U ∉ S) : m * T.mark U = 0 := by
    by_cases zero : f T = 0
    · simp [m, zero]
    have not_le (x : G) : ¬U ≤ MulAut.conj x • T := fun le =>
      zero (by rw [← hf.conj_eq x, support _ (mt (lower le) notMem)])
    exact mul_eq_zero_of_right m (by simpa [not_le] using T.card_mul_mark U)
  have vanishes (U) (notMem : U ∉ S \ {T}) : f U - m * T.mark U = 0 := by grind
  have rest : f - m • T.mark ∈ AddSubgroup.closure (mark '' (S \ {T})) :=
    ih _ (by simpa using maximal.1) congruences (lower.erase fun _ => maximal.eq_of_ge) vanishes
  simpa using add_mem (AddSubgroup.closure_mono (Set.image_mono Set.sdiff_subset) rest)
    (zsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem _ maximal.1)) m)

end Burnside

variable {Z : Subgroup ℂˣ}

namespace Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

variable (Z) in
noncomputable def twist : Representation ℂ (G × Z) V where
  toFun γ := (γ.2.1 : ℂ)⁻¹ • ρ γ.1
  map_one' := by simp
  map_mul' γ δ := by simp [smul_smul]

variable [Fintype G] [FiniteDimensional ℂ V]

end Representation
