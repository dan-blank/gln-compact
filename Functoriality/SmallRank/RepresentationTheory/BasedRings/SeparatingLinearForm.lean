import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.LatticeTopTermCongruence
variable {n : ℕ}

theorem wt_succ (t : LevelTower₂ n) (k l : ℕ) (M : ℕ → ℤ) :
    t.wt (k + 1) l M = M l • er (t.x l) + t.wt k (l + 1) M := by
  unfold LevelTower₂.wt
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [show l + (k + 1) = l + 1 + k by omega]

end SchurFunctorLifts.LL.LatticeTopTermCongruence
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeTopIndex
variable {n : ℕ}

theorem I_sub (t : LevelTower₂ n) (m : ℕ) (h : t.Up m) (a : ℕ) :
    ∀ b, a < b → b ≤ m → t.x a ∉ (t.L b).I := by
  intro b
  induction b with
  | zero => intro hb; omega
  | succ b ih =>
    intro hab hb
    have ok := (h b (by omega)).1
    have e1 : (t.L (b + 1)).I = (t.L b).I.erase (t.S b).x := ok.I'
    rw [e1]
    intro hm
    rcases Nat.lt_or_ge a b with h1 | h1
    · exact ih h1 (by omega) (Finset.mem_of_mem_erase hm)
    · have : a = b := by omega
      subst this
      exact (Finset.mem_erase.1 hm).1 rfl

theorem x_ne (t : LevelTower₂ n) (m : ℕ) (h : t.Up m) {a b : ℕ} (hab : a < b) (hb : b < m) : t.x a ≠ t.x b := by
  intro e
  have h1 : t.x b ∈ (t.L b).I := (h b hb).1.xI
  rw [← e] at h1
  exact I_sub t m h a b hab hb.le h1

theorem latticePoint_eq_of_eqOn_Ico (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) : ∀ (k l : ℕ) (M M' : ℕ → ℤ),
    (∀ q ∈ Ico l (l + k), M q = M' q) → t.sg c k l M = t.sg c k l M'
  | 0, _, _, _, _ => rfl
  | k + 1, l, M, M', h => by
    have e : M l = M' l := h l (by simp)
    have e2 := latticePoint_eq_of_eqOn_Ico t c k (l + 1) M M' (fun q hq => h q (by
      simp only [Finset.mem_Ico] at hq ⊢; omega))
    simp only [LevelTower₂.sg]
    rw [e2, e]

theorem wt_congr (t : LevelTower₂ n) (k l : ℕ) (M M' : ℕ → ℤ) (h : ∀ q ∈ Ico l (l + k), M q = M' q) :
    t.wt k l M = t.wt k l M' :=
  Finset.sum_congr rfl fun q hq => by rw [h q hq]

theorem wt_succ (t : LevelTower₂ n) (k l : ℕ) (M : ℕ → ℤ) :
    t.wt (k + 1) l M = M l • er (t.x l) + t.wt k (l + 1) M := by
  unfold LevelTower₂.wt
  have e : Ico l (l + (k + 1)) = insert l (Ico (l + 1) (l + 1 + k)) := by
    ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [e, Finset.sum_insert (by simp)]

theorem wt_zero (t : LevelTower₂ n) (k l : ℕ) (M : ℕ → ℤ) (y : Fin n)
    (h : ∀ q ∈ Ico l (l + k), t.x q ≠ y) : t.wt k l M y = 0 := by
  unfold LevelTower₂.wt
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun q hq => ?_
  have : er (t.x q) y = 0 := by
    unfold er
    exact Pi.single_eq_of_ne (h q hq).symm _
  simp [this]

theorem bt_congr_index (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) {a b : ℕ} (e : a = b) (d : W n) :
    (t.L a).bt (c a) d = (t.L b).bt (c b) d := by
  subst e; rfl

theorem weightMult_top_eq_of_class_eq_basis {L L' : Lv0 n} (S : PreLevelTowerStep L L') (ok : S.Ok) (a0 : L.B) (a : L'.B)
    (hc : S.cl a0 = L'.𝓑.b a) (d : W n) (hd : d S.x = 0) :
    L.bt a0 (d + L.h S.x a0 • er S.x) = L'.bt a d := by
  have e := ok.top a0 d hd
  rw [hc] at e
  simp only [Lv0.bt]
  rw [e]

theorem main (h : DpL) (K : StepLemmas) (t : LevelTower₂ n) (m : ℕ) (hU : t.Up m) (c : ∀ l, (t.L l).B) :
    ∀ (k l : ℕ), l + k ≤ m → ∀ᶠ M in D k l,
    (0 < k → (t.L l).h (t.x l) (t.sg c k l M) = M l ∧ (t.S l).cl (t.sg c k l M) = (t.L (l + 1)).𝓑.b (t.sg c (k - 1) (l + 1) M)) ∧
    (∀ d, (∀ q ∈ Ico l (l + k), d (t.x q) = 0) → (t.L l).bt (t.sg c k l M) (t.wt k l M + d) = (t.L (l + k)).bt (c (l + k)) d) ∧
    ∀ w, (t.L l).bt (t.sg c k l M) w ≠ 0 → (∀ q ∈ Ico l (l + k), w (t.x q) = M q) ∨
      ∃ r ∈ Ico l (l + k), (∀ q ∈ Ico l r, w (t.x q) = M q) ∧ w (t.x r) < M r := by
  intro k
  induction k with
  | zero =>
    intro l _
    refine Filter.Eventually.of_forall fun M => ⟨fun h0 => absurd h0 (lt_irrefl 0), fun d _ => ?_, fun w _ => ?_⟩
    · simp [LevelTower₂.wt, LevelTower₂.sg]
    · left; simp
  | succ k ih =>
    intro l hl
    refine (h.2.2.2.2.1 k l _).2 ?_
    filter_upwards [ih (l + 1) (by omega)] with M hM
    obtain ⟨-, hB, hC⟩ := hM
    have ok := (hU l (by omega)).1
    filter_upwards [ok.repl (t.sg c k (l + 1) M)] with j hj
    obtain ⟨hj1, hj2, -⟩ := hj
    have hne : ∀ q ∈ Ico (l + 1) (l + 1 + k), q ≠ l := fun q hq => by
      simp only [Finset.mem_Ico] at hq; omega
    have hxne : ∀ q ∈ Ico (l + 1) (l + 1 + k), t.x q ≠ t.x l := fun q hq => by
      simp only [Finset.mem_Ico] at hq
      exact (x_ne t m hU (by omega) (by omega)).symm
    have hupd : ∀ q ∈ Ico (l + 1) (l + 1 + k), Function.update M l j q = M q := fun q hq =>
      Function.update_of_ne (hne q hq) _ _
    have es : t.sg c k (l + 1) (Function.update M l j) = t.sg c k (l + 1) M :=
      latticePoint_eq_of_eqOn_Ico t c k (l + 1) _ _ hupd
    have e1 : t.sg c (k + 1) l (Function.update M l j) = (t.S l).rep (t.sg c k (l + 1) M) j := by
      simp only [LevelTower₂.sg, es, Function.update_self]
    have ew : t.wt k (l + 1) (Function.update M l j) = t.wt k (l + 1) M :=
      wt_congr t k (l + 1) _ _ hupd
    refine ⟨fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [e1, Function.update_self]; exact hj1
    · rw [e1]
      show (t.S l).cl _ = (t.L (l + 1)).𝓑.b (t.sg c k (l + 1) (Function.update M l j))
      rw [es]; exact hj2
    · intro d hd
      have hd1 : d (t.S l).x = 0 := hd l (by simp)
      have hd' : (t.wt k (l + 1) M + d) (t.S l).x = 0 := by
        have hz : t.wt k (l + 1) M (t.S l).x = 0 := wt_zero t k (l + 1) M _ hxne
        rw [Pi.add_apply, hz, zero_add]; exact hd1
      have e3 := weightMult_top_eq_of_class_eq_basis (t.S l) ok _ _ hj2 _ hd'
      rw [hj1] at e3
      have e2 : t.wt (k + 1) l (Function.update M l j) + d = t.wt k (l + 1) M + d + j • er (t.S l).x := by
        rw [wt_succ, ew, Function.update_self]
        show j • er (t.S l).x + _ + d = _
        abel
      rw [e1, e2]
      refine e3.trans ((hB d fun q hq => hd q ?_).trans (bt_congr_index t c (by omega) d))
      simp only [Finset.mem_Ico] at hq ⊢; omega
    · intro w hw
      rw [e1] at hw
      have hle : w (t.x l) ≤ j := by
        have := ((K.1 n (t.L l).toLv0 (t.x l)).2.1 _).2 w hw
        rw [show (t.x l) = (t.S l).x from rfl, hj1] at this
        exact this
      rcases lt_or_eq_of_le hle with hlt | heq
      · right
        refine ⟨l, by simp, fun q hq => ?_, ?_⟩
        · simp at hq
        · rw [Function.update_self]; exact hlt
      · have hd : (w - j • er (t.S l).x) (t.S l).x = 0 := by
          have : er (t.S l).x (t.S l).x = 1 := by simp [er]
          simp only [Pi.sub_apply, Pi.smul_apply, this, smul_eq_mul, mul_one]
          show w (t.x l) - j = 0
          omega
        have e3 := weightMult_top_eq_of_class_eq_basis (t.S l) ok _ _ hj2 _ hd
        rw [hj1, sub_add_cancel] at e3
        have hqq : ∀ q ∈ Ico (l + 1) (l + 1 + k), w (t.x q) = (w - j • er (t.S l).x) (t.x q) := fun q hq => by
          have : er (t.S l).x (t.x q) = 0 := by
            unfold er
            exact Pi.single_eq_of_ne (hxne q hq) _
          simp [this]
        rcases hC _ (by rw [← e3]; exact hw) with hA | ⟨r, hr, hr1, hr2⟩
        · left
          intro q hq
          rcases Nat.eq_or_lt_of_le (Finset.mem_Ico.1 hq).1 with e | e
          · subst e; rw [Function.update_self]; exact heq
          · have hq' : q ∈ Ico (l + 1) (l + 1 + k) := by
              simp only [Finset.mem_Ico] at hq ⊢; omega
            rw [hupd q hq', hqq q hq']; exact hA q hq'
        · right
          have hsub : ∀ q, q ∈ Ico (l + 1) r → q ∈ Ico (l + 1) (l + 1 + k) := fun q hq => by
            simp only [Finset.mem_Ico] at hq hr ⊢; omega
          refine ⟨r, ?_, fun q hq => ?_, ?_⟩
          · simp only [Finset.mem_Ico] at hr ⊢; omega
          · rcases Nat.eq_or_lt_of_le (Finset.mem_Ico.1 hq).1 with e | e
            · subst e; rw [Function.update_self]; exact heq
            · have hq' : q ∈ Ico (l + 1) r := by
                simp only [Finset.mem_Ico] at hq ⊢; omega
              rw [hupd q (hsub q hq'), hqq q (hsub q hq')]; exact hr1 q hq'
          · rw [hupd r hr, hqq r hr]; exact hr2

end LatticeTopIndex

theorem lat (h : DpL) : Lat := fun _ t m K hU c k l hl => LatticeTopIndex.main h K t m hU c k l hl

end SchurFunctorLifts.LL
end
end
section
open Filter Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterLimitHom₂
open CyclicBaseChange (tn)
variable {n : ℕ}

def mc (S : Multiset ℂ) : MonoidAlgebra ℤ ℂ := (S.map fun z => MonoidAlgebra.single z (1 : ℤ)).sum

@[simp] theorem mc_cons (a : ℂ) (S : Multiset ℂ) : mc (a ::ₘ S) = MonoidAlgebra.single a 1 + mc S := by
  simp [mc]

end UltrafilterLimitHom₂
end SchurFunctorLifts
end
end
