import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup
open scoped commutatorElement
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {P D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D]
theorem exists_hom_cusp_eq_ite (T : CuspidalExtension.ProPSurfaceGroup p g n P) (b b' : Fin n) : ∃ e : P →ₜ* Multiplicative ℤ_[p], ∀ i s, i ≠ b' → e (T.c i (ofAdd s)) = if i = b then ofAdd s else 1 := by
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨e, ⟨-, -, h⟩, -⟩ := surfaceUniversalProperty_holds p g n P T _ (padicPowersInProPGroups_holds p).2.1 1 1 (Pi.mulSingle b (ofAdd 1) / Pi.mulSingle b' (ofAdd 1)) ((map_rel_eq_prod_of_commGroup (.id _) _ _ _).trans (by simp [Finset.prod_div_distrib]))
  refine ⟨e, fun i s o => (map_apply_ofAdd_eq_conj_of_one (T.c i) (.id _) e.toMonoidHom e.continuous (if i = b then 1 else 0) 1 ((h i).trans ?_) s).trans ?_⟩ <;> by_cases k : i = b
  · subst k; simp [o]
  all_goals simp [o, k]
theorem exists_equiv_fin_sum_zero_one (γ m : ℕ) : ∃ σ : Fin (2 * γ + m + 4 + 2) ≃ Fin (m + 2) ⊕ Fin (γ + 2) ⊕ Fin (γ + 2), σ 0 = .inl 0 ∧ σ 1 = .inl 1 :=
  ⟨(((Equiv.refl _).sumCongr finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by omega)))).symm, (Equiv.symm_apply_eq _).2 (Fin.ext rfl), (Equiv.symm_apply_eq _).2 (Fin.ext rfl)⟩
end ProPGrothendieck.CurveTowers.A.P
