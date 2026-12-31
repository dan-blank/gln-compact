import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part33
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part19
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield Kv CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.T.B (IsClassKillingSubgroup InertialCentralizer InertialCentralizerPResidual IsUnbranchedOverDisc ForAllTowersWithSubfield)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
open ProPGrothendieck.CurveTowers.U (valuation_lt_one_iff_eq_zero_or_inv_notMem₈ isPlace_comap_ringEquiv place_constant_unique mem_place_of_valuation_sub_lt_one)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s x : F}
theorem valuation_lt_one_of_point_of_abv_lt_one {W : ValuationSubring F} (pt : IsSpecialFibrePoint₂ p v W) {a : F} (h : v a < 1) : W.valuation a < 1 :=
  valuation_lt_one_iff_eq_zero_or_inv_notMem₈.2 (or_iff_not_imp_left.2 fun a0 m => absurd (pt.1 _ m) (not_le.2 (by rw [map_inv₀]; exact (one_lt_inv₀ (v.pos a0)).2 h)))
theorem Sm_disc_coordinate (p2 : p ≠ 2) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (sm : IsSmoothWithCoordinate v D L x) (dk : IsDiscParameter₂ v D L W s) : IsSmoothWithCoordinate v D L s ∧ v (D s) = v (D x) ∧ v s = 1 := by
  obtain ⟨pt, un, -, aW, -, hs, φ, φs, h, -⟩ := dk
  have vs : v s = 1 := le_antisymm (pt.1 _ (aW _ hs)) ((h ⟨s, hs⟩).2.1.2 ⟨1, by simp [φs]⟩)
  have s0 : s ≠ 0 := fun o => by simp [o] at vs
  have rd : CurveTowers.F.ResidueNotPthPower v L s := ⟨un.1, vs.le, fun b bL => not_lt.1 fun c => by
    have k : W.W.valuation (s - b ^ p) < W.W.valuation s := by
      have := valuation_lt_one_of_point_of_abv_lt_one pt (a := (s - b ^ p) / s) (by rwa [map_div₀, vs, div_one])
      rw [map_div₀] at this
      exact (div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 s0))).1 this
    have e : W.W.valuation (b ^ p) = W.W.valuation s := by
      have := Valuation.map_sub_eq_of_lt_right _ k
      rwa [sub_sub_cancel_left, Valuation.map_neg] at this
    rw [map_pow] at e
    have b1 : W.W.valuation b < 1 := (pow_lt_one_iff_of_nonneg zero_le hp.out.ne_zero).1 (e ▸ un.2.1)
    exact absurd (e ▸ pow_le_pow_left₀ zero_le (un.2.2 b bL b1) p) (not_le.2 (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 s0)) un.2.1 hp.out.one_lt))⟩
  have k := ((CurveTowers.F.s0_holds p F v D L p2 na vc x sm).2 s un.1).2
  exact ⟨k.2 rd, (k.1 vs.le).1 rd, vs⟩
end
end ProPGrothendieck.CurveTowers.W
