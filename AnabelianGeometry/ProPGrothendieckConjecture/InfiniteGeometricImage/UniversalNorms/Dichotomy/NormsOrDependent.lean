import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerIndex

noncomputable section
namespace ProPGrothendieck.SO.U
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.DualityKoszulLatticeNorm AbsoluteGrothendieck.SurfaceGroupFreeCover ProPGrothendieck.SO.C
variable {p : ℕ} [hp : Fact p.Prime] {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : Subgroup Φ} {U : ℕ → Subgroup Φ} {f : ℕ → Φ → Φ → ℤ_[p]} {β : ℕ → Φ → ℤ_[p]}
variable (R U f) in
def isLevelTrivialFormCocycle : Prop := (∀ i y, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U i) (f i y)) ∧ (∀ i y y', ∀ r ∈ R, f i (y * y') r = f i y r + f i y' (y⁻¹ * r * y)) ∧ (∀ i, ∀ v ∈ U i, ∀ r ∈ R, f i v r = 0) ∧
  ∀ i j, i ≤ j → ∀ y, ∀ z ∈ U j, f i y z = cor (U i) (U j) (f j y) z
variable (R U) in
def isNormFromAllLevels (l : Φ → ℤ_[p]) : Prop := ∀ k, ∃ m, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U k) m ∧ (∀ r ∈ R, m r = 0) ∧ ∀ z ∈ U k, l z = cor (U 0) (U k) m z
theorem u2_rec {N a : ℕ → ℤ_[p]} (h : ∀ i, (p : ℤ_[p]) ∣ N i) (e : ∀ i, a i = N i * a (i + 1)) (i) : a i = 0 :=
  padicInt_eq_zero_of_forall_pow_dvd₅ fun k => k.rec (motive := fun k => ∀ i, (p : ℤ_[p]) ^ k ∣ a i) (by simp) (fun k q i => by rw [e, pow_succ']; exact mul_dvd_mul (h i) (q _)) i
omit [TopologicalSpace Φ] in
theorem finsum_quotient_conj {M : Type} [AddCommMonoid M] {V W : Subgroup Φ} (a : V.Normal) (b : W.Normal) [Finite (V ⧸ W.subgroupOf V)] {F : Φ → M} (h : ∀ g, ∀ v ∈ W, F (g * v) = F g) (y : Φ) :
    ∑ᶠ q : V ⧸ W.subgroupOf V, F (y * q.out.1 * y⁻¹) = ∑ᶠ q : V ⧸ W.subgroupOf V, F q.out.1 := by
  refine finsum_eq_of_bijective (fun q => ((⟨_, a.conj_mem _ q.out.2 y⟩ : V) : V ⧸ W.subgroupOf V)) (Finite.injective_iff_bijective.1 fun q q' e => ?_) fun q => ?_
  · rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 (by simpa [mul_assoc, Subgroup.mem_subgroupOf] using inv_mul_mul_mem_of_normal b (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)) y)
  · obtain ⟨c, e⟩ := QuotientGroup.mk_out_eq_mul (W.subgroupOf V) ⟨_, a.conj_mem _ q.out.2 y⟩
    rw [e]
    exact (h _ _ c.2).symm
variable [IsTopologicalGroup Φ] [CompactSpace Φ] (T : IsCofinalOpenNormalTower R U)
include T
theorem u2_lam (hP : ProP p Φ) (st : ∀ i, U (i + 1) ≠ U i) (h : isLevelTrivialFormCocycle R U f) : ∃ β, Fam R U β ∧ ∀ i y, ∀ r ∈ R, β i (y⁻¹ * r * y) - β i r = f i y r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have t := T.2.2.2.1
  have fi i := finite_quotient_subgroupOf_of_isOpen (U i) _ (t (i + 1)).2.1
  have ft i := Fintype.ofFinite (U i ⧸ (U (i + 1)).subgroupOf (U i))
  let N i : ℤ_[p] := Fintype.card (U i ⧸ (U (i + 1)).subgroupOf (U i))
  have hN i : (p : ℤ_[p]) ∣ N i := by
    obtain ⟨e, he⟩ := hP _ (t (i + 1)).2.1 (t (i + 1)).1
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp.1).1 ((Subgroup.relIndex_dvd_index_of_le (t i).2.2.1).trans he.dvd)
    rw [show N i = ((p ^ e : ℕ) : ℤ_[p]) from congrArg Nat.cast (Fintype.card_eq_nat_card.trans he), Nat.cast_pow]
    exact dvd_pow_self _ fun o => st i ((t i).2.2.1.antisymm (Subgroup.relIndex_eq_one.1 (by rw [he, o, pow_zero])))
  obtain ⟨s, hs⟩ : ∃ s : ℕ → Φ → ℤ_[p], ∀ i r, s i r = ∑ q : U i ⧸ (U (i + 1)).subgroupOf (U i), f (i + 1) q.out.1 r := ⟨_, fun _ _ => rfl⟩
  choose β hβ using fun r => exists_compatible_seq_of_compactSpace (X := fun _ => ℤ_[p]) (fun _ => Set.univ) (fun i => {z | z.1 = N i * z.2 + s i r}) (fun _ => isClosed_univ) (fun _ => isClosed_eq continuous_fst (by fun_prop)) fun j => by
    obtain ⟨F, -, -, e⟩ := exists_finite_descending_chain (fun _ _ => True) (fun i a b => a = N i * b + s i r) (fun _ _ _ => ⟨_, trivial, rfl⟩) j 0 trivial
    exact ⟨F, fun _ _ => trivial, e⟩
  replace hβ r i : β r i = N i * β r (i + 1) + s i r := (hβ r i).2
  have cj i y r (m : r ∈ R) : β (y⁻¹ * r * y) i - β r i = f i y r := sub_eq_zero.1 (u2_rec (a := fun i => β (y⁻¹ * r * y) i - β r i - f i y r) hN (fun i => by
    have := finsum_quotient_conj (t i).1 (t (i + 1)).1 (F := fun g => f (i + 1) (g * y) r) (fun g v u => by
      rw [show g * v * y = g * y * (y⁻¹ * v * y) by group, h2 _ (g * y) _ r m, h3 _ _ (inv_mul_mul_mem_of_normal (t _).1 u y) _ (inv_mul_mul_mem_of_normal T.1 m _), add_zero]) y
    simp only [inv_mul_cancel_right, h2 _ _ _ r m, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, ← hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [hβ _ i, hβ r i, h4 i (i + 1) i.le_succ y r ((t _).2.2.2 m), cor, finsum_eq_sum_of_fintype]
    linear_combination this) i)
  refine ⟨fun i r => β r i, ⟨fun i => ⟨⟨continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_, fun y a z b => sub_eq_zero.1 (u2_rec (a := fun i => β (y * z) i - (β y i + β z i)) hN (fun i => ?_) i)⟩, fun u a r m => ?_⟩, fun i r m => ?_⟩, cj⟩
  · obtain ⟨ε, e0, he⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p e0
    obtain ⟨F, c, d⟩ : ∃ F, ContinuousOn F R ∧ ∀ r, (p : ℤ_[p]) ^ k ∣ β r i - F r := k.rec (motive := fun k => ∀ i, ∃ F, ContinuousOn F R ∧ ∀ r, (p : ℤ_[p]) ^ k ∣ β r i - F r) (fun _ => ⟨0, continuousOn_const, by simp⟩) (fun k q i =>
      let ⟨F, c, d⟩ := q (i + 1); ⟨fun r => N i * F r + s i r, (continuousOn_const.mul c).add (funext (hs i) ▸ continuousOn_finsetSum _ fun _ _ => (h1 _ _).1.mono (t _).2.2.2), fun r => by
        rw [hβ, add_sub_add_right_eq_sub, ← mul_sub, pow_succ']; exact mul_dvd_mul (hN i) (d r)⟩) i
    exact ⟨F, c, fun r _ => he (by rw [dist_eq_norm]; exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.mem_span_singleton.2 (d r))).trans_lt hk)⟩
  · rw [hβ _ i, hβ y i, hβ z i, hs, hs, hs, Finset.sum_congr rfl fun q _ => (h1 _ _).2 y ((t _).2.2.2 a) z ((t _).2.2.2 b), Finset.sum_add_distrib]
    ring
  · simpa [h3 i _ (inv_mem a) r m, sub_eq_zero] using cj i u⁻¹ r m
  · rw [cor, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun q _ => (sub_eq_iff_eq_add.1 (cj _ q.out.1 r m)), Finset.sum_add_distrib, ← hs]
    simp [hβ r i, N, add_comm]
variable [T2Space Φ] [TotallyDisconnectedSpace Φ] (hP : ProP p Φ) (hF : IsFreeProP p (⊤ : Subgroup Φ))
include hP hF
end ProPGrothendieck.SO.U
