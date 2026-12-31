import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p}
theorem exists_mem_padicHom_eq_of_isClosed {U : OpenSubgroup Y.Q} {τ : U.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous τ) {I : Set Y.Q} (cl : IsClosed I) (x) (h : ∀ b, ∃ d : U.toSubgroup, d.1 ∈ I ∧ (p : ℤ_[p]) ^ b ∣ x - (τ d).toAdd) : ∃ d : U.toSubgroup, d.1 ∈ I ∧ τ d = ofAdd x := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  refine ((cl.preimage continuous_subtype_val).isCompact.image (continuous_toAdd.comp c)).isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε o => ?_)
  obtain ⟨b, k⟩ := PadicInt.exists_pow_neg_lt p o
  obtain ⟨d, a, e⟩ := h b
  exact ⟨_, ⟨d, a, rfl⟩, (dist_eq_norm _ _).trans_lt (((PadicInt.norm_le_pow_iff_mem_span_pow _ b).2 (Ideal.mem_span_singleton.2 e)).trans_lt k)⟩
variable {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {L : IntermediateField (Qb p) T.KK} {W : ResidueDisc₂ T.KK} {s ξ ξ' : T.KK} {C : ℕ} {n : ℤ}
  (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (pt : G.IsSpecialFibrePoint₂ p v W.W) (vs : v s = 1) (ds : v (D s) = 1)
include cv pt vs ds
theorem abv_smul_mul_pow_eq_norm {h} (h1 : W.valuation (h - 1) < 1) (κ : Qb p) : v (κ • (h * s ^ n * D s ^ p ^ C)) = ‖κ‖ := by
  have a : W.valuation h = 1 := by simpa using W.valuation.map_one_add_of_lt h1
  have b := pt.1 _ ((W.W.valuation_le_one_iff h⁻¹).1 (by rw [map_inv₀]; exact (inv_eq_one.2 a).le))
  rw [map_inv₀, inv_le_one₀ (v.pos fun o => by simp [o] at a)] at b
  simp [Algebra.smul_def, cv, vs, ds, le_antisymm (pt.1 _ ((W.W.valuation_le_one_iff _).1 a.le)) b]
include na
end ProPGrothendieck.CurveTowers.W
