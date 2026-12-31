import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative Subgroup
section
variable {Q A : Type} [Group Q] [CommGroup A] {O B U : Subgroup Q}
abbrev nT (h : O ≤ B) [(O.subgroupOf B).FiniteIndex] (l : O →* A) : B →* A := (l.comp (subgroupOfEquivOfLe h).toMonoidHom).transfer
def IsTransversal₂ (O B : Subgroup Q) {I : Type} (t : I → Q) : Prop := (∀ i, t i ∈ B) ∧ ∀ b ∈ B, ∃! i, (t i)⁻¹ * b ∈ O
variable (h : O ≤ B) [(O.subgroupOf B).FiniteIndex]
theorem transferNorm_eq_prod_of_isTransversal {I : Type} [Fintype I] {t : I → Q} (v : IsTransversal₂ O B t) (l : O →* A) (d : B) {π : I → I} {c : I → O} (e : ∀ i, d * t (π i) = t i * c i) : nT h l d = ∏ i, l (c i) := by
  let f : I ≃ B ⧸ O.subgroupOf B := .ofBijective (fun i => QuotientGroup.mk ⟨t i, v.1 i⟩) ⟨fun i j o => (v.2 _ (v.1 j)).unique ((QuotientGroup.eq (s := O.subgroupOf B)).1 o) (by simp), QuotientGroup.mk_surjective.forall.2 fun b => (v.2 b b.2).exists.imp fun i o => QuotientGroup.eq.2 o⟩
  have k : ∀ i, (t i)⁻¹ * (d * t (π i)) = c i := fun i => by rw [e, inv_mul_cancel_left]
  have ee : ∀ i, d⁻¹ • f i = f (π i) := fun i => inv_smul_eq_iff.2 (QuotientGroup.eq.2 (Set.mem_of_eq_of_mem (k i) (c i).2 : _ ∈ O))
  let _ := (O.subgroupOf B).fintypeQuotientOfFiniteIndex
  rw [nT, ProPGrothendieck.CurveTowers.A.P.transfer_eq_prod_of_section _ (fun q => ⟨t (f.symm q), v.1 _⟩) f.apply_symm_apply d (f.surjective.forall.2 fun i => by simp [ee, mem_subgroupOf, k])]
  exact (Fintype.prod_equiv f _ _ fun i => congrArg l (Subtype.ext ((k i).symm.trans (by simp [ee])))).symm
end
end ProPGrothendieck.CurveTowers.W
