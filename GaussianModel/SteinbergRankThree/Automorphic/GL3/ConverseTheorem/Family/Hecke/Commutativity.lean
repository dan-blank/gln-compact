import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Sublattices

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}
  {R : Finset (G k n)} {a b κ : G k n} {F : G k n → ℂ}

namespace HeckeAction

theorem mem_orderSet_zero : a ∈ orderSet n v 0 ↔ a ∈ Cong k n {v} 0 := mem_Cong_single.symm

theorem conj_mem (hκ : HasOrder κ v 0) (ha : a ∈ orderSet n v j) : κ * a * κ⁻¹ ∈ orderSet n v j :=
  ⟨fun w hw => by simpa using ((Agree.rfl (g := κ)).mul (ha.1 w hw)).mul (Agree.rfl (g := κ⁻¹)),
    by simpa using (hκ.mul ha.2).mul hκ.inv⟩

theorem conj_mem_iff (hκ : HasOrder κ v 0) : κ * a * κ⁻¹ ∈ orderSet n v j ↔ a ∈ orderSet n v j :=
  ⟨fun h => by simpa [mul_assoc] using conj_mem hκ.inv h, conj_mem hκ⟩

theorem reps_map (h : IsReps v j R) (φ : G k n ≃ G k n) (mem : ∀ a, φ a ∈ orderSet n v j ↔ a ∈ orderSet n v j)
    (rel : ∀ a b, φ a * (φ b)⁻¹ ∈ Cong k n {v} 0 ↔ a * b⁻¹ ∈ Cong k n {v} 0) : IsReps v j (R.map φ.toEmbedding) := by
  refine ⟨Finset.forall_mem_map.2 fun a ha => (mem a).2 (h.mem a ha), φ.surjective.forall.2 fun a ha => ?_⟩
  refine (φ.existsUnique_congr fun b => ?_).1 (h.unique a ((mem a).1 ha))
  exact and_congr (Finset.mem_map' φ.toEmbedding).symm (rel a b).symm

theorem heckeT_right_of_ne {w : Place k} (ne : w ≠ v) (ha : a ∈ SubgroupAtPlaces k n {some v}) (j : ℕ) (F : G k n → ℂ) :
    heckeT w j (right a F) = right a (heckeT w j F) := by
  obtain ⟨R, h, e⟩ := exists_isReps n w j
  funext g
  simp only [e, right]
  refine congrArg _ (Finset.sum_congr rfl fun b hb => ?_)
  rw [mul_assoc, mul_assoc, (commute_of_At (by simpa using ne) (h.mem b hb).1 ha).inv_left.eq]

theorem fixed_iff {H : Set (G k n)} : Fixed H F ↔ ∀ a ∈ H, right a F = F := forall₂_congr fun _ _ => funext_iff.symm

end HeckeAction
open HeckeAction

theorem heckeT_right (hF : Fixed (congruence n {v} 0) F) (hκ : HasOrder κ v 0) (j : ℕ) :
    heckeT v j (right κ F) = right κ (heckeT v j F) := by
  obtain ⟨R, h, e⟩ := exists_isReps n v j
  have h' := reps_map h (MulAut.conj κ⁻¹).toEquiv (fun a => conj_mem_iff hκ.inv) fun a b => by
    rw [← mem_orderSet_zero, ← mem_orderSet_zero, ← conj_mem_iff hκ.inv (a := a * b⁻¹)]
    simp [mul_assoc]
  funext g
  rw [e, right, h'.heckeT_eq hF, Finset.sum_map]
  simp [right, mul_assoc]

theorem fixed_heckeT (hF : Fixed (congruence n {v} 0) F) (w : Place k) (j : ℕ) : Fixed (congruence n {v} 0) (heckeT w j F) := by
  refine fixed_iff.2 fun κ hκ => ?_
  obtain rfl | ne := eq_or_ne w v
  · rw [← heckeT_right hF (mem_Cong_single.1 hκ).2, fixed_iff.1 hF κ hκ]
  · rw [← heckeT_right_of_ne ne (mem_Cong_single.1 hκ).1, fixed_iff.1 hF κ hκ]

end AutomorphicGLn.Family
