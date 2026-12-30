import ZilberPink.Shimura.HermitianDomains.GradingProjectors
import ZilberPink.Shimura.Counting.Statements

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Complex Finset
variable {n : ℕ} {L : LieLat n} {c c' : Fin n → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ}

variable (L) in
def hc (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := I • ad L ℂ c
variable (L) in
def IsCubeEqSelfElement (c : Fin n → ℂ) : Prop := hc L c * hc L c * hc L c = hc L c
variable (L) in
def Up (c v : Fin n → ℂ) : Prop := plH (hc L c) *ᵥ v = v

theorem isCubeEqSelfElement_of_mem_pts {y : Fin n → ℝ} (h : y ∈ pts L) : IsCubeEqSelfElement L (cc y) := by
  rw [IsCubeEqSelfElement, ← pow_three', hc, smul_pow, cube_c h, I_pow_three, neg_smul_neg]
theorem hc_sq (c : Fin n → ℂ) : hc L c * hc L c = -ad L ℂ c ^ 2 := by
  rw [hc, smul_mul_smul_comm, I_mul_I, neg_one_smul, pow_two]
theorem projMinus_eq_gradingProjector (D : LieLatticeDatum) (y : CoordVector D.n ℝ) : D.pm y = pmH (hc D.L (cc y)) := by
  rw [pmH, hc_sq, ← sub_eq_add_neg]; rfl
theorem pl_eq_plH_hc (D : LieLatticeDatum) (y : CoordVector D.n ℝ) : D.pl y = plH (hc D.L (cc y)) := by
  rw [plH, hc_sq, ← neg_add', smul_neg, add_comm]; rfl
theorem ad_grading_mulVec_eq_commutator (c w : Fin n → ℂ) : ad L ℂ (hc L c *ᵥ w) = hc L c * ad L ℂ w - ad L ℂ w * hc L c := by
  rw [hc, smul_mulVec, ad_smul, ad_bracket_eq_commutator, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem Up.wt (h : IsCubeEqSelfElement L c) {v : Fin n → ℂ} (u : Up L c v) : hc L c *ᵥ v = -v := by
  conv_lhs => rw [← u, mulVec_mulVec, H_pl h, neg_mulVec, u]
theorem Up.add {v w : Fin n → ℂ} (u : Up L c v) (u' : Up L c w) : Up L c (v + w) := by rw [Up, mulVec_add, u, u']
theorem Up.sub {v w : Fin n → ℂ} (u : Up L c v) (u' : Up L c w) : Up L c (v - w) := by rw [Up, mulVec_sub, u, u']
theorem Up.rel (h : IsCubeEqSelfElement L c) (u : Up L c (c - c')) : hc L c * hc L c' - hc L c' * hc L c = hc L c - hc L c' := by
  have e := ad_grading_mulVec_eq_commutator (L := L) c (c - c')
  rw [u.wt h, ad_neg, ad_sub] at e
  simp only [hc] at e ⊢
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) I • e
theorem Up.same (h : IsCubeEqSelfElement L c) (h' : IsCubeEqSelfElement L c') (u : Up L c (c - c')) (v : Fin n → ℂ) : Up L c v ↔ Up L c' v :=
  ⟨fun k => by rw [Up, ← k, mulVec_mulVec, (fil h (u.rel h)).2],
    fun k => by rw [Up, ← k, mulVec_mulVec, (fil h' (commutator_eq_sub_swap (u.rel h))).2]⟩
theorem PreservesBracket₂.hc (a : PreservesBracket₂ L g) (e : g * g' = 1) (c : Fin n → ℂ) : hc L (g *ᵥ c) = g * hc L c * g' := by
  rw [ShimuraZilberPink.L.hc, a.ad_eq e, ShimuraZilberPink.L.hc, mul_smul_comm, smul_mul_assoc]
theorem PreservesBracket₂.up (a : PreservesBracket₂ L g) (e : g * g' = 1) {v : Fin n → ℂ} (u : Up L c v) : Up L (g *ᵥ c) (g *ᵥ v) := by
  rw [Up, a.hc e, projPlus_conj (mul_eq_one_comm.1 e), mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 e, mul_one, ← mulVec_mulVec, u]
end ShimuraZilberPink.L
