import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeDescentStep
variable {n : ℕ}

theorem X_le {L L' : Lev n} (S : PreLevelTowerStep L.toLv0 L'.toLv0)
    (hd : ∀ a c d, d S.x = 0 → S.classMultiplicity₂ a c * L'.bt c d ≤ L.bt a (d + L.h S.x a • er S.x))
    (a' : L'.B) (j : ℤ) (c : L'.B) (V : W n) (hV : V S.x = 0) (hc : 1 ≤ L'.bt c V) :
    S.X a' j c ≤ L.eb (S.rep a' j) (V + j • er S.x) := by
  refine le_trans ?_ (L.hb (S.rep a' j) _)
  unfold PreLevelTowerStep.X
  refine ENNReal.tsum_le_tsum fun w => ?_
  split_ifs with hw
  · have h1 := hd w c V hV
    rw [hw] at h1
    have h2 : S.classMultiplicity₂ w c ≤ L.bt w (V + j • er S.x) :=
      le_trans (Nat.le_mul_of_pos_right _ hc) h1
    gcongr
  · exact zero_le

theorem down {Λ : Lim} {L L' : Lev n} {S : PreLevelTowerStep L.toLv0 L'.toLv0} (hy : Hyp Λ L L' S) (hs : Star) (h3 : L3)
    (hg : StepGood) (hp : Pull) (a' : L'.B) (ga : L'.Gd a') (Lm : L'.B → Prop) (G : Prop) (c : L'.B)
    (hc : 0 < L'.Tb a' c) (hLc : Lm c) (hpb : ∀ c, 0 < L'.T a' c → Lm c → G) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hb : ∀ᶠ j in atTop, S.X a' j c ≤ C) (P : ℤ → Prop) (hP : ∀ᶠ j in atTop, P j) :
    ∃ j, P j ∧ L.Gd (S.rep a' j) ∧ (∃ w, 0 < L.Tb (S.rep a' j) w ∧ L.h S.x w = j ∧ ∃ c, 0 < S.classMultiplicity₂ w c ∧ Lm c) ∧
      ∀ w, 0 < L.T (S.rep a' j) w → L.h S.x w = j → (∃ c, 0 < S.classMultiplicity₂ w c ∧ Lm c) → G := by
  have h1 := hg n Λ L L' S hy hs h3 a' ga
  have h2 : ∀ᶠ j in Λ.D, P j := Λ.Dle hP
  obtain ⟨j, ⟨⟨hG, hE⟩, hPj⟩, w, hw, hT, hcl⟩ := hp n Λ L L' S hy a' c C hC hc hb _ (h1.and h2)
  refine ⟨j, hPj, hG, ⟨w, hT, hw, c, hcl, hLc⟩, fun w' hT' hw' ⟨c', hc', hL'⟩ => ?_⟩
  obtain ⟨c'', hcl', hTe⟩ := hE w' hw' hT'
  have hcc : c' = c'' := by
    by_contra hne
    unfold PreLevelTowerStep.classMultiplicity₂ at hc'
    rw [hcl', Module.Basis.repr_self, Finsupp.single_apply, if_neg (fun h => hne h.symm)] at hc'
    simp at hc'
  subst hcc
  exact hpb c' (by rw [hTe]; exact hT') hL'

namespace T
variable (t : LevelTower₂ n)

theorem latticePoint_congr_of_le (c : ∀ l, (t.L l).B) (k : ℕ) : ∀ (l : ℕ) (M M' : ℕ → ℤ), (∀ q, l ≤ q → M q = M' q) →
    t.sg c k l M = t.sg c k l M' := by
  induction k with
  | zero => intro l M M' _; rfl
  | succ k ih =>
    intro l M M' h
    show (t.S l).rep (t.sg c k (l + 1) M) (M l) = (t.S l).rep (t.sg c k (l + 1) M') (M' l)
    rw [ih (l + 1) M M' (fun q hq => h q (by omega)), h l le_rfl]

theorem s_congr (k l : ℕ) (M M' : ℕ → ℤ) (h : ∀ q, l ≤ q → M q = M' q) : t.s k l M = t.s k l M' :=
  latticePoint_congr_of_le t _ k l M M' h

theorem s_rep {m l : ℕ} (hl : l < m) (M : ℕ → ℤ) :
    t.s (m - l) l M = (t.S l).rep (t.s (m - (l + 1)) (l + 1) M) (M l) := by
  have hm : m - l = (m - (l + 1)) + 1 := by omega
  rw [hm]; rfl

theorem wt_congr (k l : ℕ) (M M' : ℕ → ℤ) (h : ∀ q, l ≤ q → M q = M' q) : t.wt k l M = t.wt k l M' := by
  unfold LevelTower₂.wt
  exact Finset.sum_congr rfl fun q hq => by rw [h q (Finset.mem_Ico.1 hq).1]

theorem wt_succ (k l : ℕ) (M : ℕ → ℤ) : t.wt (k + 1) l M = M l • er (t.x l) + t.wt k (l + 1) M := by
  unfold LevelTower₂.wt
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : l < l + (k + 1))]
  have : l + (k + 1) = l + 1 + k := by omega
  rw [this]

theorem wt_add_kroneckerDelta (k l : ℕ) (M : ℕ → ℤ) : t.wt (k + 1) l (M + dl l) = t.wt (k + 1) l M + er (t.x l) := by
  rw [wt_succ, wt_succ, wt_congr t k (l + 1) (M + dl l) M (fun q hq => by
    have : q ≠ l := by omega
    simp [dl, this])]
  have : (M + dl l) l = M l + 1 := by simp [dl]
  rw [this, add_smul, one_smul]
  abel

theorem I_sub {m : ℕ} (hU : t.Up m) (l d : ℕ) (h : l + d ≤ m) : (t.L (l + d)).I ⊆ (t.L l).I := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    have h1 := (hU (l + d) (by omega)).1.I'
    have h2 : (t.L (l + (d + 1))).I = (t.L (l + d + 1)).I := rfl
    rw [h2]
    exact ((by rw [h1]; exact Finset.erase_subset _ _ : (t.L (l + d + 1)).I ⊆ (t.L (l + d)).I)).trans (ih (by omega))

theorem x_ne {m : ℕ} (hU : t.Up m) {l q : ℕ} (hl : l < q) (hq : q < m) : t.x q ≠ t.x l := by
  intro h
  have h1 : t.x q ∈ (t.L q).I := (hU q hq).1.xI
  obtain ⟨d, rfl⟩ : ∃ d, q = l + 1 + d := ⟨q - (l + 1), by omega⟩
  have h2 := I_sub t hU (l + 1) d (by omega) h1
  rw [h, (hU l (by omega)).1.I'] at h2
  exact (Finset.notMem_erase _ _) h2

theorem wt_x {m : ℕ} (hU : t.Up m) (k l : ℕ) (hk : l + 1 + k ≤ m) (M : ℕ → ℤ) : t.wt k (l + 1) M (t.x l) = 0 := by
  unfold LevelTower₂.wt
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq' := Finset.mem_Ico.1 hq
  have : t.x l ≠ t.x q := (x_ne t hU (by omega) (by omega)).symm
  simp [er, this]

end T
end LatticeDescentStep
end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeDescentStep
namespace T
variable {n : ℕ} (t : LevelTower₂ n)

def Lam (m : ℕ) (M0 : ℕ → ℤ) : (k l : ℕ) → (ℕ → ℤ) → (t.L l).B → Prop
  | 0, l, _, w => w = t.s (m - l) l (M0 + dl l)
  | k + 1, l, M, w => (t.L l).h (t.x l) w = M l ∧ ∃ c, 0 < (t.S l).classMultiplicity₂ w c ∧ Lam m M0 k (l + 1) M c

theorem Lam_succ (m : ℕ) (M0 : ℕ → ℤ) (k l : ℕ) (M : ℕ → ℤ) (w : (t.L l).B) : Lam t m M0 (k + 1) l M w ↔
    (t.L l).h (t.x l) w = M l ∧ ∃ c, 0 < (t.S l).classMultiplicity₂ w c ∧ Lam t m M0 k (l + 1) M c := Iff.rfl

theorem Lam_congr (m : ℕ) (M0 : ℕ → ℤ) (k : ℕ) : ∀ (l : ℕ) (M M' : ℕ → ℤ) (w : (t.L l).B),
    (∀ q, l ≤ q → M q = M' q) → Lam t m M0 k l M w → Lam t m M0 k l M' w := by
  induction k with
  | zero => intro l M M' w _ h; exact h
  | succ k ih =>
    intro l M M' w h hL
    obtain ⟨h1, c, hc, h2⟩ := (Lam_succ t m M0 k l M w).1 hL
    exact (Lam_succ t m M0 k l M' w).2
      ⟨by rw [h1, h l le_rfl], c, hc, ih (l + 1) M M' c (fun q hq => h q (by omega)) h2⟩

def CommonLatticeWeight (m l0 l : ℕ) (M : ℕ → ℤ) : W n := t.wt (m - l) l M + er (t.x l0)

theorem Wg_eq_succ_add_smul {m l : ℕ} (l0 : ℕ) (hl : l < m) (M : ℕ → ℤ) :
    CommonLatticeWeight t m l0 l M = CommonLatticeWeight t m l0 (l + 1) M + M l • er (t.x l) := by
  have hm : m - l = (m - (l + 1)) + 1 := by omega
  unfold CommonLatticeWeight
  rw [hm, wt_succ]
  abel

theorem Wg_succ_apply_x_eq_zero {m l0 l : ℕ} (hU : t.Up m) (hl : l < l0) (hl0 : l0 < m) (M : ℕ → ℤ) :
    CommonLatticeWeight t m l0 (l + 1) M (t.x l) = 0 := by
  unfold CommonLatticeWeight
  have h1 : t.x l ≠ t.x l0 := (x_ne t hU hl hl0).symm
  rw [Pi.add_apply, wt_x t hU (m - (l + 1)) l (by omega) M]
  simp [er, h1]

theorem one_le_weightMult_commonLatticeWeight {m l0 : ℕ} (hder : Der) (hU : t.Up m) (hl0 : l0 < m) (M0 : ℕ → ℤ)
    (hb : 1 ≤ (t.L l0).bt (t.s (m - l0) l0 (M0 + dl l0)) (t.wt (m - l0) l0 (M0 + dl l0))) (k : ℕ) :
    ∀ (l : ℕ), l + k = l0 → ∀ (M : ℕ → ℤ) (w : (t.L l).B), (∀ q, l0 ≤ q → M q = M0 q) →
      Lam t m M0 k l M w → 1 ≤ (t.L l).bt w (CommonLatticeWeight t m l0 l M) := by
  induction k with
  | zero =>
    intro l hl M w hM hL
    obtain rfl : l = l0 := by omega
    have hw : w = t.s (m - l) l (M0 + dl l) := hL
    have hm : m - l = (m - (l + 1)) + 1 := by omega
    have h1 : CommonLatticeWeight t m l l M = t.wt (m - l) l (M0 + dl l) := by
      unfold CommonLatticeWeight
      rw [hm, wt_add_kroneckerDelta, wt_congr t _ l M M0 hM]
    rw [hw, h1]
    exact hb
  | succ k ih =>
    intro l hl M w hM hL
    obtain ⟨hh, c, hc, h2⟩ := (Lam_succ t m M0 k l M w).1 hL
    have hlm : l < m := by omega
    have h1 := ih (l + 1) (by omega) M c hM h2
    have h3 := (hder n _ _ (t.S l) (hU l hlm).1).2.2.2.2.1 w c (CommonLatticeWeight t m l0 (l + 1) M)
      (Wg_succ_apply_x_eq_zero t hU (by omega) hl0 M)
    have hh' : (t.L l).h (t.S l).x w = M l := hh
    rw [hh'] at h3
    rw [Wg_eq_succ_add_smul t l0 hlm]
    exact le_trans (Nat.succ_le_of_lt (Nat.mul_pos hc h1)) h3

def Q (m : ℕ) (M0 : ℕ → ℤ) (G : Prop) (k l : ℕ) (M : ℕ → ℤ) : Prop :=
  (t.L l).Gd (t.s (m - l) l M) ∧ (∃ w, 0 < (t.L l).Tb (t.s (m - l) l M) w ∧ Lam t m M0 k l M w) ∧
    ∀ w, 0 < (t.L l).T (t.s (m - l) l M) w → Lam t m M0 k l M w → G

theorem descend {m l0 : ℕ} (hD : DpL) (hK : StepLemmas) (hU : t.Up m) (hl0 : l0 < m) (G : (ℕ → ℤ) → Prop)
    (hb : ∀ᶠ M0 in D (m - l0) l0, 1 ≤ (t.L l0).bt (t.s (m - l0) l0 (M0 + dl l0)) (t.wt (m - l0) l0 (M0 + dl l0)))
    (h6 : ∀ l < l0, ∀ᶠ M in D (m - (l + 1)) (l + 1), ∃ C : ℕ, ∀ᶠ j in atTop,
      (t.L l).eb (t.s (m - l) l (Function.update M l j)) (t.wt (m - l) l (Function.update M l j) + er (t.x l0)) ≤ C)
    (hst : ∀ᶠ M0 in D (m - l0) l0, Q t m M0 (G M0) 0 l0 M0) (k : ℕ) :
    ∀ l, l + k = l0 → ∀ p : (ℕ → ℤ) → Prop, (∀ᶠ M in D (m - l) l, p M) →
      ∀ᶠ M0 in D (m - l0) l0, ∃ M, (∀ q, l0 ≤ q → M q = M0 q) ∧ Q t m M0 (G M0) k l M ∧ p M := by
  obtain ⟨b0, b1, -, der, star, l3, -, sgd, pull⟩ := hK
  induction k with
  | zero =>
    intro l hl p hp
    obtain rfl : l = l0 := by omega
    filter_upwards [hst, hp] with M0 a b
    exact ⟨M0, fun _ _ => rfl, a, b⟩
  | succ k ih =>
    intro l hl p hp
    have hll : l < l0 := by omega
    have hlm : l < m := by omega
    have hm : m - l = (m - (l + 1)) + 1 := by omega
    have h1 : ∀ᶠ M in D (m - (l + 1)) (l + 1), ∀ᶠ j in atTop, p (Function.update M l j) := by
      rw [hm] at hp
      exact (hD.2.2.2.2.1 (m - (l + 1)) l p).1 hp
    filter_upwards [ih (l + 1) (by omega) _ (h1.and (h6 l hll)), hb] with M0 h hb0
    obtain ⟨M, hag, ⟨gd, ⟨c, hc, hLc⟩, hpb⟩, hpj, C, hC⟩ := h
    have hok := hU l hlm
    have hy : Hyp t.Λ (t.L l) (t.L (l + 1)) (t.S l) := ⟨b0, b1, der, hok.1, hok.2⟩
    have hup : ∀ (j : ℤ) q, l + 1 ≤ q → Function.update M l j q = M q := fun j q hq =>
      Function.update_of_ne (by omega) _ _
    have hs : ∀ j, t.s (m - l) l (Function.update M l j) = (t.S l).rep (t.s (m - (l + 1)) (l + 1) M) j := fun j => by
      rw [s_rep t hlm, s_congr t _ (l + 1) _ M (hup j), Function.update_self]
    have hW : ∀ j, CommonLatticeWeight t m l0 l (Function.update M l j) = CommonLatticeWeight t m l0 (l + 1) M + j • er (t.S l).x := fun j => by
      rw [Wg_eq_succ_add_smul t l0 hlm, Function.update_self]
      unfold CommonLatticeWeight
      rw [wt_congr t _ (l + 1) _ M (hup j)]
      rfl
    have hV := one_le_weightMult_commonLatticeWeight t der hU hl0 M0 hb0 k (l + 1) (by omega) M c hag hLc
    have hbd : ∀ᶠ j in atTop, (t.S l).X (t.s (m - (l + 1)) (l + 1) M) j c ≤ (C : ℝ≥0∞) := by
      filter_upwards [hC] with j hj
      refine (X_le (t.S l) (der n _ _ (t.S l) hok.1).2.2.2.2.1 _ j c _ (Wg_succ_apply_x_eq_zero t hU hll hl0 M) hV).trans ?_
      rw [← hW j, ← hs j]
      have hj' : (t.L l).eb (t.s (m - l) l (Function.update M l j)) (CommonLatticeWeight t m l0 l (Function.update M l j)) ≤ C := hj
      exact_mod_cast hj'
    obtain ⟨j, hpj', hgd, ⟨w, hT, hw, c', hc', hL'⟩, hpb'⟩ :=
      down hy star l3 sgd pull _ gd (Lam t m M0 k (l + 1) M) (G M0) c hc hLc hpb C (ENNReal.natCast_ne_top C) hbd _ hpj
    refine ⟨Function.update M l j, fun q hq => ?_, ⟨?_, ⟨w, ?_, ?_⟩, ?_⟩, hpj'⟩
    · rw [hup j q (by omega)]; exact hag q hq
    · rw [hs]; exact hgd
    · rw [hs]; exact hT
    · refine (Lam_succ t m M0 k l _ w).2 ⟨?_, c', hc', Lam_congr t m M0 k (l + 1) M _ c' (fun q hq => (hup j q hq).symm) hL'⟩
      rw [Function.update_self]; exact hw
    · intro w' hT' hL''
      rw [hs] at hT'
      obtain ⟨h1', c2, h2', h3'⟩ := (Lam_succ t m M0 k l _ w').1 hL''
      rw [Function.update_self] at h1'
      exact hpb' w' hT' h1' ⟨c2, h2', Lam_congr t m M0 k (l + 1) _ M c2 (hup j) h3'⟩

end T
end LatticeDescentStep

end SchurFunctorLifts.LL
end
end
