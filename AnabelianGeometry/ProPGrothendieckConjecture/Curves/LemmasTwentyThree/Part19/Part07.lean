import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part29

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {ξ ξ' s y y' a : T.KK} {ρ : ℝ} {n : ℕ} {H : Subgroup Y.Q} {E E' : Y.Q → ℤ_[p]} {g : Y.Q}
  (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O : OpenSubgroup Y.Q}
theorem mem_mapsIntoFinitePadicExtension_iff_exists {e : H →* Multiplicative ℤ_[p]} : g ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e n ↔ ∃ h : g ∈ H, (p : ℤ_[p]) ^ n ∣ (e ⟨g, h⟩).toAdd := ⟨by rintro ⟨d, m, rfl⟩; exact ⟨d.2, Ideal.mem_span_singleton.1 m⟩, fun ⟨h, m⟩ => ⟨⟨g, h⟩, Ideal.mem_span_singleton.2 m, rfl⟩⟩
theorem cl_op {e : O.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous e) : IsOpen (CurveTowers.T.B.CharacterLevelSubgroup₂ e n : Set Y.Q) := O.isOpen.isOpenMap_subtype_val _ ((congrArg IsOpen (Set.ext fun d => (PadicInt.norm_le_pow_iff_mem_span_pow (e d).toAdd n).symm.trans mem_closedBall_zero_iff.symm)).mpr ((IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-n : ℤ)) (zpow_ne_zero _ (NeZero.ne _))).preimage (continuous_toAdd.comp c)))
include z
include na
include cv
variable (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af O) s)
include sm
omit sm z
variable {L : IntermediateField (Qb p) T.KK} {W : CurveTowers.T.L.ResidueDisc₂ T.KK}
omit na cv in
theorem cl_w (pt : IsSpecialFibrePoint₂ p v W.W) : (v a < 1 → W.valuation a < 1) ∧ (W.valuation a = 1 → v a = 1) := by
  have k (h : 1 ≤ W.valuation a) : 1 ≤ v a := by
    have a0 : a ≠ 0 := fun q => by simp [q] at h
    have := pt.1 _ ((W.W.valuation_le_one_iff a⁻¹).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h))
    rwa [map_inv₀, inv_le_one₀ (v.pos a0)] at this
  exact ⟨fun l => not_le.1 fun q => l.not_ge (k q), fun e => (pt.1 _ ((W.W.valuation_le_one_iff a).1 e.le)).antisymm (k e.ge)⟩
theorem hasPowerOrderAt_smul_mul (dk : CurveTowers.T.L.IsDiscParameter₂ v D L W s) (vs : v s = 1) (ds : v (D s) = 1) {C j : ℕ} {N : ℤ} {c : Qb p} (c0 : c ≠ 0) (h : HasPowerOrderAt T v D L W s ξ C N) (m : a ∈ L) (k : HasSameResidue v a (y ^ p ^ C)) (k' : HasSameResidue v (y ^ p ^ C) y') (w : W.valuation (y' * s ^ j) = 1) :
    HasPowerOrderAt T v D L W s (c • (y * ξ)) C (N - j) := by
  obtain ⟨pt, un, -, a1, a2, hs, φ, -, -, b1, b2⟩ := dk
  have s0 : s ≠ 0 := v.pos_iff.1 (vs ▸ one_pos)
  have mb := mul_mem m (pow_mem un.1 j)
  replace w : W.valuation (a * s ^ j) = 1 := w ▸ W.valuation.map_eq_of_sub_lt (w.symm ▸ (cl_w pt).1 (by rw [← sub_mul, v.map_mul, v.map_pow, vs, one_pow, mul_one]; exact (k.tr na k').2))
  obtain ⟨b, bA, e⟩ := (a2 _ mb).2 ((W.W.valuation_le_one_iff _).1 w.le)
  obtain ⟨V, v1, v2⟩ := b1 0 (by simp)
  obtain ⟨κ, -, -, f⟩ := (b2 V 0 v1 v2).2 ⟨b, bA⟩
  replace f := (W.W.valuation_le_one_iff _).2 (a1 _ f)
  rw [map_zero, sub_zero, map_div₀, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 s0))] at f
  have q : W.valuation (a * s ^ j - algebraMap _ _ κ) < 1 := sub_add_sub_cancel (a * s ^ j) b _ ▸ W.valuation.map_add_lt ((cl_w pt).1 e) (f.trans_lt un.2.1)
  have k1 : W.valuation (algebraMap _ _ κ) = 1 := w ▸ W.valuation.map_eq_of_sub_lt (by rwa [w, Valuation.map_sub_swap])
  have k0 : algebraMap _ T.KK κ ≠ 0 := fun o => by simp [o] at k1
  obtain ⟨κ', h, mh, h1, h2⟩ := h
  have u : W.valuation (a * s ^ j / algebraMap _ _ κ * h - 1) < 1 := by
    rw [show a * s ^ j / algebraMap _ _ κ * h - 1 = (a * s ^ j - algebraMap _ _ κ) / algebraMap _ _ κ + a * s ^ j / algebraMap _ _ κ * (h - 1) by field_simp; ring]
    exact W.valuation.map_add_lt (by rwa [map_div₀, k1, div_one]) (by rwa [map_mul, map_div₀, w, k1, div_one, one_mul])
  have va : v a = 1 := by simpa [vs] using (cl_w pt).2 w
  refine ⟨c ^ p ^ C * κ * κ', _, mul_mem (div_mem mb (L.algebraMap_mem κ)) mh, u, ?_⟩
  rw [← abv_smul_mul_pow_eq_norm cv pt vs ds (n := N - j) (C := C) u]
  rw [← abv_smul_mul_pow_eq_norm cv pt vs ds (n := N) (C := C) h1] at h2
  convert (HasSameLeadingTerm₂.rf (w := v) (pow_ne_zero (p ^ C) ((_root_.map_ne_zero (algebraMap (Qb p) T.KK)).2 c0))).mul na (HasSameLeadingTerm₂.mul na (show HasSameLeadingTerm₂ v (y ^ p ^ C) a from (k.sy na).2.trans_eq va.symm) h2) using 1
  rw [HasSameLeadingTerm₂, show (c ^ p ^ C * κ * κ') • (a * s ^ j / algebraMap _ _ κ * h * s ^ (N - j) * D s ^ p ^ C) = algebraMap _ _ c ^ p ^ C * (a * κ' • (h * s ^ N * D s ^ p ^ C)) by
    simp only [Algebra.smul_def, map_mul, map_pow, zpow_sub₀ s0, zpow_natCast]; field_simp, Algebra.smul_def c, mul_pow, mul_pow]
end ProPGrothendieck.CurveTowers.W
