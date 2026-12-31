import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part41
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part38

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Multiplicative Topology Subgroup
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ exists_eq_algebraMap_add_mul_of_mem valuation_mul_lt_one_of_mem₃)
open ProPGrothendieck.CurveTowers.W hiding CuspidalCircleCondition CuspidalDiscCondition CuspidalLeadCondition CuspidalModelCondition CuspidalLeadingTermExists D0 ForAllCuspidalTowers ForAllSurfaceGroupEndomorphisms ForAllCuspidalDiscData CuspidalLayerLemma CuspidalConnectingLemma CuspidalOrbitLemma MembersOfGenusPredPrime ForAllCuspidalCurves FreeLayersOverBase
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s a : F}
  (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (dk : IsDiscParameter₂ v D L W s)
include vc dk
theorem norm_eq_one_of_valuation_algebraMap_eq_one {c : Qb p} (h : W.valuation (algebraMap _ F c) = 1) : ‖c‖ = 1 := (vc c ▸ dk.1.1 _ ((W.W.valuation_le_one_iff _).1 h.le)).eq_of_not_lt fun o => (valuation_lt_one_of_point_of_abv_lt_one dk.1 (vc c ▸ o)).ne h
theorem exists_eq_smul_principalUnit (m : a ∈ L) (h : W.valuation a = 1) : ∃ κ : Qb p, ‖κ‖ = 1 ∧ ∃ g ∈ L, W.valuation (g - 1) < 1 ∧ a = κ • g := by
  obtain ⟨b, i, j⟩ := (dk.2.2.2.2.1 a m).2 ((W.W.valuation_le_one_iff _).1 h.le)
  obtain ⟨κ, b, i', rfl⟩ := exists_eq_algebraMap_add_mul_of_mem ⟨dk, vc⟩ b i
  have k : W.valuation (a - algebraMap _ _ κ) < 1 := by simpa [sub_add_eq_sub_sub] using W.valuation.map_add_lt (valuation_lt_one_of_point_of_abv_lt_one dk.1 j) (valuation_mul_lt_one_of_mem₃ ⟨dk, vc⟩ i')
  have u := (W.valuation.map_eq_of_sub_lt (W.valuation.map_sub_swap _ _ ▸ h ▸ k)).trans h
  have κ0 : algebraMap _ F κ ≠ 0 := fun o => by simp [o] at u
  exact ⟨κ, norm_eq_one_of_valuation_algebraMap_eq_one vc dk u, _, div_mem m (L.algebraMap_mem κ), by rwa [div_sub_one κ0, map_div₀, u, div_one], by rw [Algebra.smul_def, mul_div_cancel₀ _ κ0]⟩
include na
end
end ProPGrothendieck.CurveTowers.V
