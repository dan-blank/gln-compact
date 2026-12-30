module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.NormalFields.Quotients
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.NormalFields.Directions

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.NormalFields
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open AbcNumberFields.V.Sharp (absAt)
open Fintype (card)
open AbcNumberFields.Extra.Towers.Normal.NormalFields.Quotients AbcNumberFields.Extra.Towers.Normal.NormalFields.Directions

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

theorem pow_hundred_le_of_fair {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : (a + b + 2) ^ 100 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  refine Nat.pow_le_pow_right (by omega) ?_
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem add_two_le {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 := pow_hundred_le_of_fair hG b
  have h2 : a + b + 2 ≤ (a + b + 2) ^ 100 := Nat.le_self_pow (by norm_num) _
  omega

theorem thousand_le {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : 1000 ≤ G b := by
  have h1 := pow_hundred_le_of_fair hG b
  have h2 : 2 ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
  have h3 : 1000 ≤ 2 ^ 100 := by norm_num
  omega

theorem le_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := add_two_le hG b; omega).trans (le_iterate hG k (G b))

theorem iterate_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') {i : ℕ} (hi : i ≤ 9) (b : ℕ) :
    G^[i] b ≤ G' b := by
  have e : G^[9] b = G^[i] (G^[9 - i] b) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  calc G^[i] b ≤ G^[i] (G^[9 - i] b) := (h.1.1.iterate i) (le_iterate h.1 _ _)
    _ = G^[9] b := e.symm
    _ ≤ G' b := h.2 b

theorem le_of_step {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (b : ℕ) : G b ≤ G' b :=
  iterate_le_of_step h (i := 1) (by norm_num) b

theorem pow_le_two_pow (b k : ℕ) : b ^ k ≤ 2 ^ (b * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem add_four_le_sq (v : ℕ) : v + 4 ≤ (v + 2) ^ 2 := by nlinarith

theorem add_le_mul_of_two_le {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

theorem pow_eight_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g : ℕ) :
    (a + G (G (G g)) + 4) ^ 8 ≤ G' g := by
  have h3 : a + G (G (G g)) + 4 ≤ (a + G (G (G g)) + 2) ^ 2 := add_four_le_sq _
  have h1 := pow_hundred_le_of_fair h.1 (G (G (G g)))
  have h2 : G (G (G (G g))) ≤ G' g := iterate_le_of_step h (i := 4) (by norm_num) g
  calc (a + G (G (G g)) + 4) ^ 8 ≤ ((a + G (G (G g)) + 2) ^ 2) ^ 8 := Nat.pow_le_pow_left h3 8
    _ = (a + G (G (G g)) + 2) ^ 16 := by ring
    _ ≤ (a + G (G (G g)) + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G' g := h1.trans h2

theorem eliminantSize_le (M Q : ℕ) (hQ : M + 4 ≤ Q) :
    Chevalley.eliminantSize M M ≤ 2 ^ (8 * Q ^ 4) := by
  unfold Chevalley.eliminantSize
  refine (pow_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := Nat.pow_le_pow_left (show M + 2 ≤ Q by omega) 3
  calc (M + M + 3) * (4 * (M + 2) ^ 3) ≤ (2 * Q) * (4 * Q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * Q ^ 4 := by ring

theorem transferSize_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g : ℕ) :
    Chevalley.transferSize (G (G (G g))) (G (G (G g))) ≤ 2 ^ G' g := by
  set M := G (G (G g)) with hMdef
  set Q := a + M + 4 with hQdef
  have hM : 1000 ≤ M := thousand_le h.1 _
  have hQ8 : Q ^ 8 ≤ G' g := pow_eight_le h g
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) hQ8)
  have heS := eliminantSize_le M Q (by omega)
  have heS2 : 2 ≤ Chevalley.eliminantSize M M := by
    unfold Chevalley.eliminantSize
    exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have hq4 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have hq8 : 36 * Q ^ 7 ≤ Q ^ 8 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have e3 : (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ Q ^ 8 :=
    calc (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ (9 * Q ^ 4) * (4 * Q ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * Q ^ 7 := by ring
      _ ≤ Q ^ 8 := hq8
  have hbase : Chevalley.eliminantSize M M + (M + 1) + 3 ≤ 2 ^ (8 * Q ^ 4 + (M + 4)) :=
    calc Chevalley.eliminantSize M M + (M + 1) + 3 ≤ Chevalley.eliminantSize M M * (M + 4) := by
          have := add_le_mul_of_two_le heS2 (show 2 ≤ M + 4 by omega)
          omega
      _ ≤ 2 ^ (8 * Q ^ 4) * 2 ^ (M + 4) := Nat.mul_le_mul heS Nat.lt_two_pow_self.le
      _ = 2 ^ (8 * Q ^ 4 + (M + 4)) := (pow_add _ _ _).symm
  have e2 : 4 * (M + 1 + 2) ^ 3 ≤ 4 * Q ^ 3 := by
    have := Nat.pow_le_pow_left (show M + 1 + 2 ≤ Q by omega) 3
    omega
  unfold Chevalley.transferSize
  conv_lhs => unfold Chevalley.eliminantSize
  calc (Chevalley.eliminantSize M M + (M + 1) + 3) ^ (4 * (M + 1 + 2) ^ 3)
        ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * (M + 1 + 2) ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * Q ^ 3) := Nat.pow_le_pow_right (by positivity) e2
    _ = 2 ^ ((8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Q ^ 8) := Nat.pow_le_pow_right (by norm_num) e3

theorem trace_bound_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    G g * (1 + ((Chevalley.eliminantSize (G (G (G g))) (G (G (G g)))) ^ G (G (G g)) + G (G (G g)) +
      (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 *
      Chevalley.eliminantSize (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g := by
  have hGg : G g ≤ G (G (G g)) := le_iterate h.1 2 (G g)
  have hGGg : G (G g) ≤ G (G (G g)) := le_iterate h.1 1 (G (G g))
  have hQ8 := pow_eight_le h g
  set M := G (G (G g)) with hMdef
  set Q := a + M + 4 with hQdef
  have hM : 1000 ≤ M := thousand_le h.1 _
  set eS := Chevalley.eliminantSize M M with heSdef
  have heS : eS ≤ 2 ^ (8 * Q ^ 4) := eliminantSize_le M Q (by omega)
  have hexp : (m + r) ^ s + 1 ≤ Q := by
    have h1 : (m + r) ^ s ≤ (m + r + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have h2 : (m + r + 1) ^ s ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hq1 : 1 ≤ Q := by omega
  have hq2 : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right hq1 (by norm_num)
  have hq4 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right hq1 (by norm_num)
  have hq5 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have hq13 : 13 ≤ Q ^ 5 := by omega
  have hq8 : 87 * Q ^ 5 ≤ Q ^ 8 := by
    have hc : 87 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
    calc 87 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ hc
      _ = Q ^ 8 := by ring
  have hA : eS ^ M ≤ 2 ^ (8 * Q ^ 5) := by
    calc eS ^ M ≤ (2 ^ (8 * Q ^ 4)) ^ M := Nat.pow_le_pow_left heS M
      _ = 2 ^ (8 * Q ^ 4 * M) := by rw [← pow_mul]
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by
          calc 8 * Q ^ 4 * M ≤ 8 * Q ^ 4 * Q := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * Q ^ 5 := by ring)
  have hB : (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ (8 * Q ^ 5) := by
    calc (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ Q ^ ((m + r) ^ s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Q ^ Q := Nat.pow_le_pow_right hq1 hexp
      _ ≤ 2 ^ (Q * Q) := pow_le_two_pow Q Q
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by rw [← sq]; omega)
  have hC : M + 2 ≤ 2 ^ (8 * Q ^ 5) := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    have : 2 ^ Q ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : eS ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2 ≤ 2 ^ (8 * Q ^ 5 + 2) := by
    have e4 : 2 ^ (8 * Q ^ 5 + 2) = 4 * 2 ^ (8 * Q ^ 5) := by
      rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have h6 : (eS ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) :=
    (Nat.pow_le_pow_left hN 6).trans_eq (by rw [← pow_mul])
  have h3 : eS ^ 3 ≤ 2 ^ (8 * Q ^ 4 * 3) := (Nat.pow_le_pow_left heS 3).trans_eq (by rw [← pow_mul])
  have hsq : 1 + G g ^ 2 ≤ 2 ^ (Q ^ 2) := by
    have : G g ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : Q ^ 2 < 2 ^ (Q ^ 2) := Nat.lt_two_pow_self
    omega
  set E := (8 * Q ^ 5 + 2) * 6 + 8 * Q ^ 4 * 3 + Q ^ 2 with hEdef
  have hP : (eS ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * eS ^ 3 * (1 + G g ^ 2) ≤ 2 ^ E := by
    calc _ ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) * 2 ^ (8 * Q ^ 4 * 3) * 2 ^ (Q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h6 h3) hsq
      _ = 2 ^ E := by rw [hEdef, pow_add, pow_add]
  have h1P : 1 + (eS ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * eS ^ 3 * (1 + G g ^ 2) ≤
      2 ^ (E + 1) := by
    have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have e2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    omega
  have hGQ : G g ≤ 2 ^ Q := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    omega
  have hexpo : Q + (E + 1) ≤ G' g := by
    have : Q + (E + 1) ≤ 87 * Q ^ 5 := by rw [hEdef]; omega
    omega
  calc _ ≤ 2 ^ Q * 2 ^ (E + 1) := Nat.mul_le_mul hGQ h1P
    _ = 2 ^ (Q + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) hexpo

theorem size_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g k m r s : ℕ) (hk : k ≤ G g) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ G' g ∧ k + m * k ≤ G' g := by
  have h1 := pow_hundred_le_of_fair h.1 (G g)
  have h2 : G (G g) ≤ G' g := iterate_le_of_step h (i := 2) (by norm_num) g
  have hG := thousand_le h.1 g
  have hma : m + r + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) _) ha
  set u := a + G g + 2 with hudef
  have huPowMono : u ^ 5 ≤ u ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  constructor
  · calc 100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ 100 * u * (2 * u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 3)
      _ = 800 * u ^ 4 := by ring
      _ ≤ u ^ 5 := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ G' g := huPowMono.trans (h1.trans h2)
  · calc k + m * k = (m + 1) * k := by ring
      _ ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 2 := (sq u).symm
      _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G' g := huPowMono.trans (h1.trans h2)

theorem hasRelation_mono {ι : Type} {e e' : ℕ} {R R' : ℝ} {t : ι → ℚ} (he : e ≤ e') (hR : R ≤ R')
    (h : HasRelation e R t) : HasRelation e' R' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, hz⟩

theorem exceptional_mono {ι F : Type} [CommRing F] {e e' : ℕ} {t : ι → F} (he : e ≤ e')
    (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, BoundedLaws.bounded_mono he hb, hz⟩

omit [Fintype σ] [DecidableEq σ] in
theorem sheet_size_mono (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {g g' : ℕ}
    (hg : g ≤ g') (h : 𝒮.Size ρ g) : 𝒮.Size ρ g' := by
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := h
  have hP : ∀ q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), BoundedPoly g q → BoundedPoly g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => BoundedLaws.bounded_mono hg (hq.2 k)⟩
  exact ⟨hγ.trans hg, hP _ hW, hP _ hB, fun l => hP _ (hA l), fun i => BoundedLaws.bounded_mono hg (hρ i)⟩

theorem ht_nonneg (q : ℚ) : 0 ≤ ht q :=
  div_nonneg (Height.zero_le_logHeight₁ q) (Nat.cast_nonneg _)

end AbcNumberFields.Extra.Towers.Normal.NormalFields
