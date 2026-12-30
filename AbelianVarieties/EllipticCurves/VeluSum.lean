import AbelianVarieties.EllipticCurves.ExtensionFieldPoints

namespace Map
open WeierstrassCurve Polynomial
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : WeierstrassCurve K}

lemma incl_eq_zero {Q : W.toAffine.Point} : incl F W Q = 0 ↔ Q = 0 :=
  map_eq_zero_iff _ (ptMap_injective _)

lemma veluGy_eq_zero_iff {Q : W.toAffine.Point} (h : Q ≠ 0) : veluGy Q = 0 ↔ 2 • Q = 0 := by
  rw [two_nsmul, add_eq_zero_iff_neg_eq, veluGy]
  refine ⟨fun e => pt_ext (neg_ne_zero.2 h) h (xCoord_neg₆ _) ?_, fun e => ?_⟩
  · linear_combination yCoord_neg h + e
  · linear_combination (congrArg yc e) - yCoord_neg h

lemma twoTorsionPolynomial_ne_zero [W.IsElliptic] : W.twoTorsionPolynomial.toPoly ≠ 0 := fun e => by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Cubic.mk.inj ((Cubic.toPoly_eq_zero_iff _).1 e)
  refine W.isUnit_Δ.ne_zero ?_
  rw [Δ, h₂, h₄]
  linear_combination -2 * W.b₄ ^ 3 * h₁

lemma add_sub_eq {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : xc P ≠ xc Q) :
    xc (P + Q) - xc Q = (veluGx Q + (yc P - yc Q) / (xc P - xc Q) * veluGy Q) / (xc P - xc Q) ∧
    yc (P + Q) - yc Q =
      veluGy Q - ((yc P - yc Q) / (xc P - xc Q) + W.a₁) * (xc (P + Q) - xc Q) := by
  have h0 : P + Q ≠ 0 := fun e => h (by rw [eq_neg_of_add_eq_zero_left e, xCoord_neg₆])
  obtain ⟨l, h₁, h₂, -, h₃⟩ := chord' hP (neg_ne_zero.2 h0) hQ (by abel)
  rw [xCoord_neg₆] at h₂ h₃
  rw [yCoord_neg h0] at h₂
  rw [h₁, mul_div_cancel_right₀ _ (sub_ne_zero.2 h), eq_div_iff (sub_ne_zero.2 h), veluGy]
  exact ⟨by rw [← veluGy, ← h₃, mul_comm], by linear_combination -h₂⟩

lemma velu_pair {P : Pt W F} {Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : xc P ≠ algebraMap K F (xc Q)) :
    veluX {Q} (xc P) - xc P =
      ∑ R ∈ {Q, -Q}, (xc (P + incl F W R) - algebraMap K F (xc R)) ∧
    veluY {Q} (xc P) (yc P) - yc P =
      ∑ R ∈ {Q, -Q}, (yc (P + incl F W R) - algebraMap K F (yc R)) := by
  have hd := sub_ne_zero.2 h
  obtain ⟨h₁, h₂⟩ := add_sub_eq hP (incl_eq_zero.not.2 hQ) (by simpa)
  obtain ⟨h₃, h₄⟩ := add_sub_eq hP (incl_eq_zero.not.2 (neg_ne_zero.2 hQ)) (by simpa)
  rw [h₁] at h₂
  rw [h₃] at h₄
  simp only [xCoord_incl, yCoord_incl] at h₁ h₂ h₃ h₄
  by_cases e : 2 • Q = 0
  · have hg := (veluGy_eq_zero_iff hQ).2 e
    have e' : -Q = Q := by rwa [two_nsmul, add_eq_zero_iff_neg_eq] at e
    have hg' : veluGy (incl F W Q) = 0 := by
      simpa [veluGy, map_ofNat] using congrArg (algebraMap K F) hg
    simp only [e', Finset.pair_eq_singleton, Finset.sum_singleton, h₁, h₂, veluX, veluY, veluV,
      veluU, if_pos e, Algebra.smul_def, map_mul, map_sub, map_pow, hg, hg']
    simp only [veluGx, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, xCoord_incl, yCoord_incl,
      baseChange_a]
    constructor <;> field_simp <;> ring
  · have e' : Q ≠ -Q := fun e' => e (by rw [two_nsmul, add_eq_zero_iff_eq_neg]; exact e')
    simp only [Finset.sum_pair e', h₁, h₂, h₃, h₄]
    simp only [veluX, veluY, veluV, veluU, if_neg e, Finset.sum_singleton, Algebra.smul_def,
      veluGx, veluGy, xCoord_incl, yCoord_incl, xCoord_neg₆, yCoord_neg hQ, baseChange_a]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    constructor <;> field_simp <;> ring

lemma veluX_sub (S : Finset W.toAffine.Point) (x : F) :
    veluX S x - x = ∑ Q ∈ S, (veluX {Q} x - x) := by
  simp [veluX]

lemma veluY_sub (S : Finset W.toAffine.Point) (x y : F) :
    veluY S x y - y = ∑ Q ∈ S, (veluY {Q} x y - y) := by
  simp only [veluY, sub_sub_cancel_left, Finset.sum_singleton, Finset.sum_neg_distrib]

variable [W.IsElliptic] {G : AddSubgroup W.toAffine.Point} {S : Finset W.toAffine.Point}
  (hS : ∀ Q ∈ S, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S → -Q = Q)) (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S ∨ -Q ∈ S)
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) [v.IsTrivialOn K]
include hS hG

lemma diff_eq : (G : Set W.toAffine.Point) \ {0} = S.biUnion fun Q => {Q, -Q} := by
  ext R
  simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨h, h0⟩ => (hG R h h0).elim (fun h => ⟨R, h, .inl rfl⟩) fun h => ⟨-R, h, by simp⟩, ?_⟩
  rintro ⟨Q, hQ, rfl | rfl⟩ <;> simp [hS _ hQ]

omit hG [W.IsElliptic] in
lemma pairwiseDisjoint_pair :
    (S : Set W.toAffine.Point).PairwiseDisjoint fun Q => ({Q, -Q} : Finset _) := by
  intro Q hQ R hR e
  have e' : -Q ≠ R := fun e' => e (((hS Q hQ).2.2 (e' ▸ hR)).symm.trans e')
  simp [Function.onFun, e, e', neg_eq_iff_eq_neg, e.symm, e'.symm]

lemma finite_G : Finite G :=
  Set.Finite.of_sdiff (diff_eq hS hG ▸ Finset.finite_toSet _) (Set.finite_singleton 0)

lemma not_mem_iff {P : Pt W F} :
    P ∉ G.map (incl F W) ↔ P ≠ 0 ∧ ∀ Q ∈ S, xc P ≠ algebraMap K F (xc Q) := by
  refine ⟨fun h => ⟨fun e => h (e ▸ zero_mem _), fun Q hQ e => h ?_⟩, ?_⟩
  · have hQ' : incl F W Q ∈ G.map (incl F W) := ⟨Q, (hS Q hQ).1, rfl⟩
    rcases eq_or_eq_neg (P := P) (fun e => h (e ▸ zero_mem _)) (incl_eq_zero.not.2 (hS Q hQ).2.1)
      (e.trans (xCoord_incl Q).symm) with rfl | rfl
    exacts [hQ', neg_mem hQ']
  · rintro ⟨h0, h⟩ ⟨Q, hQ, rfl⟩
    rcases hG Q hQ (incl_eq_zero.not.1 h0) with e | e <;> simpa using h _ e

theorem velu_sum {P : Pt W F} (hP : P ∉ G.map (incl F W)) :
    veluX S (xc P) = xc P + ∑ᶠ Q ∈ (G : Set W.toAffine.Point) \ {0},
      (xc (P + incl F W Q) - algebraMap K F (xc Q)) ∧
    veluY S (xc P) (yc P) = yc P + ∑ᶠ Q ∈ (G : Set W.toAffine.Point) \ {0},
      (yc (P + incl F W Q) - algebraMap K F (yc Q)) := by
  obtain ⟨h0, h⟩ := (not_mem_iff hS hG).1 hP
  simp only [diff_eq hS hG, finsum_mem_coe_finset, Finset.sum_biUnion (pairwiseDisjoint_pair hS),
    ← sub_eq_iff_eq_add', veluX_sub S, veluY_sub S]
  exact ⟨Finset.sum_congr rfl fun Q hQ => (velu_pair h0 (hS Q hQ).2.1 (h Q hQ)).1,
    Finset.sum_congr rfl fun Q hQ => (velu_pair h0 (hS Q hQ).2.1 (h Q hQ)).2⟩

theorem velu_trace [Fintype G] {P : Pt W F} (hP : P ∉ G.map (incl F W)) :
    veluX S (xc P) = ∑ Q : G, (xc (P + incl F W Q) - algebraMap K F (xc Q.1)) ∧
    veluY S (xc P) (yc P) = ∑ Q : G, (yc (P + incl F W Q) - algebraMap K F (yc Q.1)) := by
  have e (f : W.toAffine.Point → F) :
      ∑ Q : G, f Q = f 0 + ∑ᶠ Q ∈ (G : Set W.toAffine.Point) \ {0}, f Q := by
    rw [← finsum_mem_insert f (by simp) (diff_eq hS hG ▸ Finset.finite_toSet _),
      Set.insert_sdiff_singleton, Set.insert_eq_of_mem G.zero_mem, ← finsum_set_coe_eq_finsum_mem,
      ← finsum_eq_sum_of_fintype]
    rfl
  rw [e fun Q => xc (P + incl F W Q) - algebraMap K F (xc Q),
    e fun Q => yc (P + incl F W Q) - algebraMap K F (yc Q), map_zero, add_zero]
  simpa [show xc (0 : W.toAffine.Point) = 0 from rfl, show yc (0 : W.toAffine.Point) = 0 from rfl]
    using velu_sum hS hG hP

lemma velu_add {P g : Pt W F} (hP : P ∉ G.map (incl F W)) (hg : g ∈ G.map (incl F W)) :
    veluX S (xc (P + g)) = veluX S (xc P) ∧
      veluY S (xc (P + g)) (yc (P + g)) = veluY S (xc P) (yc P) := by
  have := finite_G hS hG
  have := Fintype.ofFinite G
  have h := velu_trace hS hG (mt (add_mem_cancel_right hg).1 hP)
  obtain ⟨g, hg, rfl⟩ := hg
  have e (f : Pt W F → F) :
      ∑ Q : G, f (P + incl F W g + incl F W Q) = ∑ Q : G, f (P + incl F W Q) := by
    simpa [add_assoc] using
      Equiv.sum_comp (Equiv.addLeft (⟨g, hg⟩ : G)) fun Q => f (P + incl F W Q)
  simp only [h, velu_trace hS hG hP, Finset.sum_sub_distrib, e, and_self]

lemma exists_near {P : Pt W F} (hP : P ∉ G.map (incl F W)) (h : P ∈ G.map (incl F W) ⊔ E₁ _ v) :
    ∃ R : Pt W F, 1 < v (xc R) ∧ veluX S (xc P) = veluX S (xc R) ∧
      veluY S (xc P) (yc P) = veluY S (xc R) (yc R) := by
  obtain ⟨g, hg, R, hR, rfl⟩ := AddSubgroup.mem_sup.1 h
  rw [add_mem_cancel_left hg] at hP
  exact ⟨R, hR.resolve_left fun e => hP (e ▸ zero_mem _), add_comm g R ▸ velu_add hS hG hP hg⟩

end Map
