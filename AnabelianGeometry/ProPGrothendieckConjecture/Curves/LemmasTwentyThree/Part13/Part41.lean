import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part33
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part45

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield Kv CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.T.B (IsClassKillingSubgroup InertialCentralizer InertialCentralizerPResidual IsUnbranchedOverDisc ForAllTowersWithSubfield)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
open ProPGrothendieck.CurveTowers.U (valuation_lt_one_iff_eq_zero_or_inv_notMem₈ isPlace_comap_ringEquiv place_constant_unique mem_place_of_valuation_sub_lt_one valuation_comap_lt_one_iff₇)
open ProPGrothendieck.CurveTowers.U.M (tower_mem_fixedField_iff₂)
variable {p : ℕ} [hp : Fact p.Prime]
theorem valuation_lt_one_iff_eq_const_add_parameter_mul {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s : F} (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (dk : IsDiscParameter₂ v D L W s) (s0 : s ≠ 0) {a : F} (m : a ∈ W.A) :
    W.valuation a < 1 ↔ ∃ (b : Qb p) (a' : F), ‖b‖ < 1 ∧ a' ∈ W.A ∧ a = algebraMap _ _ b + s * a' := by
  obtain ⟨pt, un, -, aW, -, hs, φ, -, -, h1, h2⟩ := dk
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨V, z, k⟩ := h1 0 (by simp)
    obtain ⟨b, -, b1, b2⟩ := (h2 V 0 z k).2 ⟨a, m⟩
    obtain ⟨c, c1, c2⟩ := z.2 a m
    refine ⟨b, _, place_constant_unique z.1 c1 b1 ▸ c2 h, b2, ?_⟩
    rw [map_zero, sub_zero, mul_div_cancel₀ _ s0, add_sub_cancel]
  · rintro ⟨b, a', b1, m', rfl⟩
    refine Valuation.map_add_lt _ (valuation_lt_one_of_point_of_abv_lt_one pt (by rwa [vc])) ?_
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le un.2.1 ((W.W.valuation_le_one_iff _).2 (aW _ m'))
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q}
variable {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {a Nn : ℕ} {τ : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]} (h : ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a) τ) {w : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {W : ResidueDisc₂ T.KK} {s X : T.KK} {ϖ : Qb p}
end ProPGrothendieck.CurveTowers.W
