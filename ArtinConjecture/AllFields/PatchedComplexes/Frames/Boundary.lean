import ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
namespace ArtinAllFields.CyclicPatchedModules
open ArtinSoluble Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R] [IsLocalRing R]

theorem bdryAll_le_iff {𝔭 : Ideal (S.𝔸 O N)} (h : 𝔭.IsPrime) : bdryAll S O N ≤ 𝔭 ↔ ∃ I, S.IsFamily I ∧ S.famIdeal O I ≤ 𝔭 := by
  rw [bdryAll, h.prod_le]; simp

theorem bdryAll_le_famIdeal {I} (h : S.IsFamily I) : bdryAll S O N ≤ S.famIdeal O I := Ideal.prod_le_inf.trans (Finset.inf_le (by simpa))

open Classical in
theorem bdryAll_eq (v : S.primes) : bdryAll S O N = S.bdry O N * ∏ I : S.Fam N with S.IsFamily I ∧ ¬ ∀ u, I u = I v, S.famIdeal O I := by
  rw [bdryAll, ← Finset.prod_filter_mul_prod_filter_not _ fun I : S.Fam N => ∀ u, I u = I v, Finset.filter_filter, Finset.filter_filter]
  refine congrArg (· * _) (Eq.symm (Finset.prod_nbij' (fun I _ => I) (· v) (fun I h => ?_) (fun I h => ?_) (fun _ _ => rfl) (fun I h => ?_) fun _ _ => rfl))
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  · exact ⟨⟨I.card, Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h.1), by simpa using (Finset.card_lt_iff_ne_univ I).2 h.2, fun _ => rfl⟩, by simp⟩
  · obtain ⟨r, a, b, c⟩ := h.1
    obtain rfl := c v
    exact ⟨fun k => by simp [k] at a, fun k => by simp [k] at b⟩
  · exact (funext h.2).symm

theorem bdryAll_le (v : S.primes) : bdryAll S O N ≤ S.bdry O N := Ideal.le_of_dvd ⟨_, bdryAll_eq v⟩

end ArtinAllFields.CyclicPatchedModules
