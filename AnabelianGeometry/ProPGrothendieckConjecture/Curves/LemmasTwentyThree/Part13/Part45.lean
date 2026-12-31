import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem disc_parameter_abv_derivation_eq {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L x W s} (p2 : p ≠ 2) (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
    (h : IsSmoothWithCoordinate v D L x) (k : IsDiscParameter₂ v D L W s) : IsSmoothWithCoordinate v D L s ∧ v (D s) = v (D x) := by
  obtain ⟨pt, un, -, -, -, m, φ, f1, f2, -⟩ := k
  have s1 : v s = 1 := le_antisymm (pt.1 _ (W.W.mem_of_valuation_le_one _ un.2.1.le)) (by simpa [f1] using (f2 ⟨s, m⟩).2.1.2 ⟨1, rfl⟩)
  have s0 : s ≠ 0 := v.pos_iff.1 (s1 ▸ one_pos)
  have r : ResidueNotPthPower v L s := ⟨un.1, s1.le, fun b o => not_lt.1 fun q => by
    have a : W.W.valuation ((s - b ^ p) / s) < 1 := by
      have := (W.W.valuation_le_one_iff _).2 (pt.2.1 ((s - b ^ p) / s / s) (by simpa [s1] using q))
      rw [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using s0)] at this
      exact this.trans_lt un.2.1
    have e := W.W.valuation.map_one_sub_of_lt a
    rw [one_sub_div s0, sub_sub_cancel, map_div₀, div_eq_one_iff_eq (by simpa using s0), map_pow] at e
    have := un.2.2 b o ((pow_lt_one_iff hp.out.ne_zero).1 (e ▸ un.2.1))
    exact (pow_lt_self_of_lt_one₀ (by simpa [pos_iff_ne_zero] using s0) un.2.1 hp.out.one_lt).not_ge (e.ge.trans (pow_le_pow_left' this p))⟩
  have := (s0_holds p F v D L p2 na cv x h).2 s un.1
  exact ⟨this.2.2 r, (this.2.1 s1.le).1 r⟩
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q}
end ProPGrothendieck.CurveTowers.W
