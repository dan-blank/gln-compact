import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Finset
open ProPGrothendieck.CurveTowers.A.P (DistinguishedElements)
open ProPGrothendieck.CurveTowers.W (Lw IsTransversal₂ nT NormCongruentModulo HasSameResidue)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
  (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {V : OpenSubgroup Y.Q} {x m m' : T.KK} (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af V) x) (x1 : v (D x) = 1) {χ e₀ : V.toSubgroup →* Multiplicative ℤ_[p]} (lm : IsLeadApproximation T v D ζ χ m 1) (m1 : v m = 1)
include na cv z sm x1 lm m1
theorem e2_ex (fn : W.NormFormsOnRadicialLayer) {I : Subgroup Y.Q} (hI : (I : Set Y.Q) = DistinguishedElements T v) (cI : IsClosed (I : Set Y.Q)) : ∃ d : V.toSubgroup, d.1 ∈ I ∧ χ d = ofAdd 1 := by
  obtain ⟨y, ky⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z V χ lm.1 1
  have cω : HasSameResidue v (p ^ 1 * D y / y) m := ⟨m1.le, W.abv_logDeriv_kummerRoot_sub_lead_lt na cv z sm lm ky (by rw [v.map_mul, x1, mul_one, pow_one]; exact (W.abv_prime_eq_inv_pos_lt_one cv).2.2)⟩
  obtain ⟨-, g, gI, g1, -⟩ := W.exists_lead_hasSameResidue_in_layer na cv z sm fn ky rfl ((cω.one na m1).trans x1.symm)
  exact e2_d lm.1 cI (hI.ge gI) (pow_one (p : ℤ_[p]) ▸ g1)
end ProPGrothendieck.CurveTowers.V
