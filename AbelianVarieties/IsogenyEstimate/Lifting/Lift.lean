import AbelianVarieties.IsogenyEstimate.Lifting.LiftingRing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.L.VeluLiftCongruence

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 y1 : L} {hx : x1 ∈ O} {hy : y1 ∈ O}

theorem algebraMap_liftingRing_eq_C (c : O) : algebraMap O (AA O x1 y1 hx hy) c =
    algebraMap (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) (MvPolynomial.C c) := rfl

theorem liftRing_induction (Q : AA O x1 y1 hx hy → Prop) (hC : ∀ c : O, Q (algebraMap O _ c))
    (hX : Q (xA O x1 y1 hx hy)) (hY : Q (yA O x1 y1 hx hy))
    (hadd : ∀ a b, Q a → Q b → Q (a + b)) (hmul : ∀ a b, Q a → Q b → Q (a * b))
    (hdiv : ∀ a s, IsUnit s → Q s → Q (a * s) → Q a) (b : AA O x1 y1 hx hy) : Q b := by
  have hp : ∀ p : MvPolynomial (Fin 2) O, Q (algebraMap _ (AA O x1 y1 hx hy) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [← algebraMap_liftingRing_eq_C]; exact hC c
    | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
    | mul_X p n hp =>
      rw [map_mul]; refine hmul _ _ hp ?_
      fin_cases n
      · exact hX
      · exact hY
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (pT O x1 y1 hx hy).primeCompl b
  exact hdiv b _ (IsLocalization.map_units _ s) (hp _) (by rw [hps]; exact hp p)

theorem step {S : Type} [CommRing S] (γ1 γ2 : AA O x1 y1 hx hy →+* S) (J J' : Ideal S)
    (hJJ : ∀ a b, a ∈ J → b ∈ J → a * b ∈ J') (hδ : ∀ b, γ1 b - γ2 b ∈ J)
    (hO : ∀ c : O, γ1 (algebraMap O _ c) = γ2 (algebraMap O _ c))
    (d1 d2 : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy))
    (h1O : VanishesOnValuationSubring (O := O) d1) (h2O : VanishesOnValuationSubring (O := O) d2)
    (h1x : d1 (xA O x1 y1 hx hy) = 2 * yA O x1 y1 hx hy)
    (h1y : d1 (yA O x1 y1 hx hy) = legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy))
    (h2x : d2 (xA O x1 y1 hx hy) = 0) (h2y : d2 (yA O x1 y1 hx hy) = 1)
    (hy2 : IsUnit (2 * yA O x1 y1 hx hy)) (l hh : AA O x1 y1 hx hy) (hl : γ1 l = γ2 l)
    (h1l : d1 l = 0) (h2l : IsUnit (d2 l)) (hhh : γ1 hh = γ2 hh) (h1hh : IsUnit (d1 hh)) :
    ∀ b, γ1 b - γ2 b ∈ J' := by
  obtain ⟨u, hu⟩ : ∃ u, u = γ2 (Ring.inverse (2 * yA O x1 y1 hx hy)) *
      (γ1 (xA O x1 y1 hx hy) - γ2 (xA O x1 y1 hx hy)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (γ1 (yA O x1 y1 hx hy) - γ2 (yA O x1 y1 hx hy)) -
      γ2 (legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy)) * u := ⟨_, rfl⟩
  have hE : ∀ b, γ1 b - γ2 b - γ2 (d1 b) * u - γ2 (d2 b) * v ∈ J' := by
    refine liftRing_induction _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; rw [hO c, h1O c, h2O c]; simp
    · have h2 : γ2 (2 * yA O x1 y1 hx hy) * γ2 (Ring.inverse (2 * yA O x1 y1 hx hy)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hy2, map_one]
      have e : γ1 (xA O x1 y1 hx hy) - γ2 (xA O x1 y1 hx hy) - γ2 (d1 (xA O x1 y1 hx hy)) * u -
          γ2 (d2 (xA O x1 y1 hx hy)) * v = 0 := by
        rw [h1x, h2x, map_zero, hu]
        linear_combination (-(γ1 (xA O x1 y1 hx hy) - γ2 (xA O x1 y1 hx hy))) * h2
      rw [e]; exact J'.zero_mem
    · have e : γ1 (yA O x1 y1 hx hy) - γ2 (yA O x1 y1 hx hy) - γ2 (d1 (yA O x1 y1 hx hy)) * u -
          γ2 (d2 (yA O x1 y1 hx hy)) * v = 0 := by
        rw [h1y, h2y, map_one, hv]; ring
      rw [e]; exact J'.zero_mem
    · intro a b ha hb
      have e : γ1 (a + b) - γ2 (a + b) - γ2 (d1 (a + b)) * u - γ2 (d2 (a + b)) * v =
          (γ1 a - γ2 a - γ2 (d1 a) * u - γ2 (d2 a) * v) +
            (γ1 b - γ2 b - γ2 (d1 b) * u - γ2 (d2 b) * v) := by
        simp only [map_add]; ring
      rw [e]; exact J'.add_mem ha hb
    · intro a b ha hb
      have e : γ1 (a * b) - γ2 (a * b) - γ2 (d1 (a * b)) * u - γ2 (d2 (a * b)) * v =
          γ2 a * (γ1 b - γ2 b - γ2 (d1 b) * u - γ2 (d2 b) * v) +
            γ2 b * (γ1 a - γ2 a - γ2 (d1 a) * u - γ2 (d2 a) * v) +
            (γ1 a - γ2 a) * (γ1 b - γ2 b) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [e]
      exact J'.add_mem (J'.add_mem (J'.mul_mem_left _ hb) (J'.mul_mem_left _ ha))
        (hJJ _ _ (hδ a) (hδ b))
    · intro a s hs hsQ hasQ
      have e : γ2 s * (γ1 a - γ2 a - γ2 (d1 a) * u - γ2 (d2 a) * v) =
          (γ1 (a * s) - γ2 (a * s) - γ2 (d1 (a * s)) * u - γ2 (d2 (a * s)) * v) -
            γ2 a * (γ1 s - γ2 s - γ2 (d1 s) * u - γ2 (d2 s) * v) -
            (γ1 a - γ2 a) * (γ1 s - γ2 s) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [← Ideal.unit_mul_mem_iff_mem _ (hs.map γ2), e]
      exact J'.sub_mem (J'.sub_mem hasQ (J'.mul_mem_left _ hsQ)) (hJJ _ _ (hδ a) (hδ s))
  have hvJ : v ∈ J' := by
    have h := hE l
    rw [hl, h1l, map_zero, sub_self, zero_mul, sub_zero, zero_sub, neg_mem_iff] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (h2l.map γ2)).1 h
  have huJ : u ∈ J' := by
    have h := hE hh
    rw [hhh, sub_self, zero_sub] at h
    have e : γ2 (d1 hh) * u = -(-(γ2 (d1 hh) * u) - γ2 (d2 hh) * v) - γ2 (d2 hh) * v := by ring
    refine (Ideal.unit_mul_mem_iff_mem _ (h1hh.map γ2)).1 ?_
    rw [e]; exact J'.sub_mem (J'.neg_mem h) (J'.mul_mem_left _ hvJ)
  intro b
  have e : γ1 b - γ2 b = (γ1 b - γ2 b - γ2 (d1 b) * u - γ2 (d2 b) * v) + γ2 (d1 b) * u +
      γ2 (d2 b) * v := by ring
  rw [e]; exact J'.add_mem (J'.add_mem (hE b) (J'.mul_mem_left _ huJ)) (J'.mul_mem_left _ hvJ)

end Ring

end

end IsogenyEstimate.L.VeluLiftCongruence
