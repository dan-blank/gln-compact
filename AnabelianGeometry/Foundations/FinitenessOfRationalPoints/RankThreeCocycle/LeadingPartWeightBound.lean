import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketWeights

namespace PadicSections
namespace B
namespace LeadingPartWeight

variable {E : Type}

theorem homog_single (l : List E) (c : ℤ) : Homog l.length (Finsupp.single l c) := by
  intro l' hl'
  have h := Finsupp.support_single_subset hl'
  rw [Finset.mem_singleton] at h
  rw [h]

theorem prj_homog {n : ℕ} {g : WordCombination₃ E} (hg : Homog n g) (d : ℕ) :
    prj d g = if n = d then g else 0 := by
  ext l
  simp only [prj, Finsupp.filter_apply]
  by_cases hl : g l = 0
  · split_ifs <;> simp [hl]
  · have h := hg l (Finsupp.mem_support_iff.2 hl)
    split_ifs with h1 h2 h2 <;> simp_all

theorem prj_zero' (d : ℕ) : prj d (0 : WordCombination₃ E) = 0 := by
  ext l
  simp [prj, Finsupp.filter_apply]

theorem prj_add (d : ℕ) (f g : WordCombination₃ E) : prj d (f + g) = prj d f + prj d g := by
  simp [prj, Finsupp.filter_add]

theorem prj_smul (d : ℕ) (c : ℤ) (f : WordCombination₃ E) : prj d (c • f) = c • prj d f := by
  ext l
  simp [prj, Finsupp.filter_apply]

theorem prj_apply (d : ℕ) (f : WordCombination₃ E) (l : List E) :
    prj d f l = if l.length = d then f l else 0 := by
  simp [prj, Finsupp.filter_apply]

theorem prj_map (φ : WordCombination₃ E →+ WordCombination₃ E) (s : ℕ)
    (hφ : ∀ (l : List E) (c : ℤ), Homog (l.length + s) (φ (Finsupp.single l c)))
    (d : ℕ) (f : WordCombination₃ E) : prj (d + s) (φ f) = φ (prj d f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [prj_zero']
  | add f g hf hg => rw [map_add, prj_add, hf, hg, prj_add, map_add]
  | single l c =>
    rw [prj_homog (hφ l c), prj_homog (homog_single l c)]
    by_cases h : l.length = d
    · simp [h]
    · have h' : ¬ l.length + s = d + s := by omega
      simp [h]

noncomputable def adWordHom (x : Fin 3 → E) (u : Fin 3 → ℤ) : WordCombination₃ E →+ WordCombination₃ E where
  toFun := wordBracket₂ x u
  map_zero' := by simp [wordBracket₂]
  map_add' f g := by
    simp only [wordBracket₂, Finsupp.mapDomain_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← smul_add]
    congr 1
    abel

theorem adWordHom_apply (x : Fin 3 → E) (u : Fin 3 → ℤ) (f : WordCombination₃ E) : adWordHom x u f = wordBracket₂ x u f := rfl

theorem homog_adWordHom_single (x : Fin 3 → E) (u : Fin 3 → ℤ) (l : List E) (c : ℤ) :
    Homog (l.length + 1) (adWordHom x u (Finsupp.single l c)) := by
  intro l' hl'
  classical
  rw [Finsupp.mem_support_iff] at hl'
  by_contra hne
  apply hl'
  simp only [adWordHom_apply, wordBracket₂, Finsupp.mapDomain_single, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [if_neg, if_neg]
  · simp
  · intro h; apply hne; rw [← h]; simp
  · intro h; apply hne; rw [← h]; simp


theorem Fil_anti (p : ℕ) (wt : E → ℕ) {n n' : ℕ} (h : n ≤ n') {g : WordCombination₃ E}
    (hg : g ∈ Fil p wt n') : g ∈ Fil p wt n := by
  rw [memFil] at hg ⊢
  intro l
  exact (pow_dvd_pow _ (by omega)).trans (hg l)

theorem Fil_prj (p : ℕ) (wt : E → ℕ) (n d : ℕ) {g : WordCombination₃ E} (hg : g ∈ Fil p wt n) :
    prj d g ∈ Fil p wt n := by
  rw [memFil] at hg ⊢
  intro l
  rw [prj_apply]
  split_ifs
  · exact hg l
  · exact dvd_zero _

theorem Fil_of_prj (p : ℕ) (wt : E → ℕ) (n : ℕ) (g : WordCombination₃ E)
    (h : ∀ d, prj d g ∈ Fil p wt n) : g ∈ Fil p wt n := by
  rw [memFil]
  intro l
  have h' := (memFil p wt n _).1 (h l.length) l
  rwa [prj_apply, if_pos rfl] at h'

theorem Fil_smul' (p : ℕ) (wt : E → ℕ) (n : ℕ) (c : ℤ) {g : WordCombination₃ E} (hg : g ∈ Fil p wt n) :
    c • g ∈ Fil p wt n := by
  rw [memFil] at hg ⊢
  intro l
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact (hg l).mul_left c

section
variable {p w₁ r : ℕ} {Λ : WeightedWordData p w₁}

theorem prj_der (δ : WordDerivationPair Λ r) (k : Fin 2) (d : ℕ) (f : WordCombination₃ Λ.E) :
    prj d (δ.der k f) = δ.der k (prj d f) := by
  have h := prj_map (δ.der k) 0
    (fun l c => by simpa using δ.der_hom k _ _ (homog_single l c)) d f
  simpa using h

theorem prj_adWord (x : Fin 3 → E) (u : Fin 3 → ℤ) (d : ℕ) (f : WordCombination₃ E) :
    prj (d + 1) (wordBracket₂ x u f) = wordBracket₂ x u (prj d f) :=
  prj_map (adWordHom x u) 1 (homog_adWordHom_single x u) d f

theorem prj_D (δ : WordDerivationPair Λ r) (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (d : ℕ)
    (f : WordCombination₃ Λ.E) :
    prj (d + 1) (δ.D v j u a f) = (p : ℤ) ^ v • (a 0 • δ.der 0 (prj (d + 1) f) +
      a 1 • δ.der 1 (prj (d + 1) f)) + (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj d f) := by
  simp only [WordDerivationPair.D, prj_add, prj_smul, prj_der, prj_adWord]

end


theorem smul_mem' (S : AddSubgroup (WordCombination₃ E)) (c : ℤ) {g : WordCombination₃ E} (hg : g ∈ S) : c • g ∈ S := by
  induction c using Int.induction_on with
  | zero => rw [zero_smul]; exact S.zero_mem
  | succ n ih => rw [add_smul, one_smul]; exact S.add_mem ih hg
  | pred n ih => rw [sub_smul, one_smul]; exact S.sub_mem ih hg

theorem prj_zero_eq_zero_of_nil {g : WordCombination₃ E} (hg : g [] = 0) : prj 0 g = 0 := by
  ext l
  rw [prj_apply]
  split_ifs with hl
  · rw [List.length_eq_zero_iff.1 hl]; exact hg
  · rfl

theorem top (hst : BracketWeightStrict) (hs : PrimePowSmulWeightShift) (p : ℕ) [Fact p.Prime] (w₁ r v j : ℕ)
    (Λ : WeightedWordData p w₁) (δ : WordDerivationPair Λ r) (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ)
    (k : Fin 3) (hk : ¬ (p : ℤ) ∣ u k) (n : ℕ) (g : WordCombination₃ Λ.E) (hgP : g ∈ Λ.P)
    (hg : g ∈ Fil p Λ.wt n) (hx : (p : ℤ) ^ (n + 1 - w₁) ∣ g [Λ.x k])
    (hD : ∀ d, 2 ≤ d → prj d (δ.D v j u a g) ∈ Fil p Λ.wt (n + v + 1)) :
    g ∈ Fil p Λ.wt (n + 1) := by
  classical
  have hzero : ∀ d, g.support.sup List.length + 1 ≤ d → prj d g = 0 := by
    intro d hd
    ext l
    rw [prj_apply]
    split_ifs with hl
    · by_contra h
      have := Finset.le_sup (f := List.length) (Finsupp.mem_support_iff.2 h)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h
      omega
    · rfl
  have key : ∀ t d, g.support.sup List.length + 1 ≤ d + t → prj d g ∈ Fil p Λ.wt (n + 1) := by
    intro t
    induction t with
    | zero =>
      intro d hd
      rw [hzero d (by omega)]
      exact (Fil p Λ.wt (n + 1)).zero_mem
    | succ t ih =>
      intro d hd
      have h1 := ih (d + 1) (by omega)
      rcases d with _ | d
      · rw [prj_zero_eq_zero_of_nil (Λ.P_nil g hgP)]
        exact (Fil p Λ.wt (n + 1)).zero_mem
      · have hpd := hD (d + 1 + 1) (by omega)
        rw [prj_D] at hpd
        have hA : (p : ℤ) ^ v • (a 0 • δ.der 0 (prj (d + 1 + 1) g) +
            a 1 • δ.der 1 (prj (d + 1 + 1) g)) ∈ Fil p Λ.wt (n + v + 1) := by
          rw [show n + v + 1 = n + 1 + v by omega]
          exact (hs p Λ.wt (n + 1) v _).2 ((Fil p Λ.wt (n + 1)).add_mem
            (Fil_smul' _ _ _ _ (δ.der_fil 0 _ _ h1)) (Fil_smul' _ _ _ _ (δ.der_fil 1 _ _ h1)))
        have hB : (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj (d + 1) g) ∈ Fil p Λ.wt (n + w₁ + 1 + j) := by
          have h2 := (Fil p Λ.wt (n + v + 1)).sub_mem hpd hA
          rw [add_sub_cancel_left] at h2
          rwa [show n + w₁ + 1 + j = n + v + 1 by omega]
        have hadw := (hs p Λ.wt (n + w₁ + 1) j _).1 hB
        refine hst p w₁ Λ u k hk n (prj (d + 1) g) (Λ.P_deg g hgP _) ?_ (Fil_prj _ _ _ _ hg) hadw
        rw [prj_apply]
        split_ifs
        · exact hx
        · exact dvd_zero _
  exact Fil_of_prj _ _ _ _ (fun d => key (g.support.sup List.length + 1) d (by omega))


end LeadingPartWeight

end B
end PadicSections
