import Mathlib
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.FixedPlacesFinite
import AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

noncomputable section

namespace PadicSections
namespace G

section
variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

theorem resV_eq_of_valuation_sub_lt_one (V : B.HPlace kb F) {f : F} {a : kb}
    (h : V.1.valuation (f - algebraMap kb F a) < 1) : ConstantBaseChange.residueValue V f = a := by
  have he : ∃ a : kb, V.1.valuation (f - algebraMap kb F a) < 1 := ⟨a, h⟩
  unfold ConstantBaseChange.residueValue
  rw [dif_pos he]
  have h2 := Classical.choose_spec he
  by_contra hne
  have h3 : V.1.valuation (algebraMap kb F (a - Classical.choose he)) < 1 := by
    have e : algebraMap kb F (a - Classical.choose he) =
        (f - algebraMap kb F (Classical.choose he)) - (f - algebraMap kb F a) := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h)
  rw [PadicSections.V.CPDeg1_vconst V (sub_ne_zero.2 (Ne.symm hne))] at h3
  exact lt_irrefl _ h3

theorem resV_eq_zero_of_notMem (V : B.HPlace kb F) {f : F} (hf : f ∉ V.1) : ConstantBaseChange.residueValue V f = 0 := by
  have he : ¬ ∃ a : kb, V.1.valuation (f - algebraMap kb F a) < 1 := by
    rintro ⟨a, ha⟩
    apply hf
    have e : f = (f - algebraMap kb F a) + algebraMap kb F a := by ring
    rw [e]
    exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 ha.le) (V.2.1 a)
  unfold ConstantBaseChange.residueValue
  rw [dif_neg he]

theorem resV_push [IsAlgClosed kb] (hF : B.IsFunField kb F) (s : B.ConstantPreservingAut₃ kb F) {Q : ℕ}
    (hs : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q) (hQ : 1 ≤ Q) {f : F}
    (hf : s.σ f = f) (V : B.HPlace kb F) :
    ConstantBaseChange.residueValue (B.HPlace.push s V) f = ConstantBaseChange.residueValue V f ^ Q := by
  have hf' : s.σ.symm f = f := by
    conv_lhs => rw [← hf]
    exact RingEquiv.symm_apply_apply _ _
  by_cases hfV : f ∈ V.1
  · obtain ⟨a, ha⟩ := PadicSections.V.CPDeg1_value hF V hfV
    rw [resV_eq_of_valuation_sub_lt_one V ha]
    apply resV_eq_of_valuation_sub_lt_one
    have h1 := B.HPlace.push_lt_iff s V (f - algebraMap kb F (a ^ Q)) 1
    have e0 : s.σ.symm (f - algebraMap kb F (a ^ Q)) = f - algebraMap kb F a := by
      rw [RingEquiv.symm_apply_eq, map_sub, hf, hs, map_pow]
    rw [e0] at h1
    simp only [map_one] at h1
    exact h1.2 ha
  · rw [resV_eq_zero_of_notMem V hfV, zero_pow (by omega)]
    apply resV_eq_zero_of_notMem
    intro h
    apply hfV
    have h2 : s.σ.symm.toRingHom f ∈ V.1 := (ValuationSubring.mem_comap).1 h
    simpa [hf'] using h2

theorem resV_iter [IsAlgClosed kb] (hF : B.IsFunField kb F) (s : B.ConstantPreservingAut₃ kb F) {Q : ℕ}
    (hs : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q) (hQ : 1 ≤ Q) {f : F}
    (hf : s.σ f = f) (V : B.HPlace kb F) (i : ℕ) :
    ConstantBaseChange.residueValue ((B.HPlace.push s)^[i] V) f = ConstantBaseChange.residueValue V f ^ (Q ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', resV_push hF s hs hQ hf, ih, ← pow_mul, ← pow_succ]

end

end G
end PadicSections

namespace PadicSections
namespace G

theorem pow_pow_eq_self_of_pow_eq_self {L : Type} [Monoid L] {x : L} {Q : ℕ} (h : x ^ Q = x) (i : ℕ) :
    x ^ (Q ^ i) = x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih, h]

theorem teichmullerMap_one {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p) :
    om.om 1 = 1 := by
  have h1 : om.om 1 = om.om 1 * om.om 1 := by rw [← om.mul, one_mul]
  have h0 : om.om 1 ≠ 0 := by
    intro h
    obtain ⟨n, hn, hr⟩ := om.root 1 one_ne_zero
    have hp : 2 ≤ p ^ n := by
      have := (Fact.out : p.Prime).two_le
      calc 2 ≤ p := this
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
    rw [h, zero_pow (by omega)] at hr
    exact zero_ne_one hr
  exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)

theorem teichmullerMap_pow {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p)
    (x : AlgebraicClosure k) (t : ℕ) : om.om (x ^ t) = om.om x ^ t := by
  induction t with
  | zero => simp [teichmullerMap_one]
  | succ t ih => rw [pow_succ, om.mul, ih, pow_succ]

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {F : Type} [Field F]
  [Algebra (AlgebraicClosure k) F]

theorem comap_push_eq_of_fixes (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hfix : ∀ x : K, s.σ (ι x) = ι x) (W : B.HPlace (AlgebraicClosure k) F) :
    (B.HPlace.push s W).1.comap ι = W.1.comap ι := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  change s.σ.symm (ι x) ∈ W.1 ↔ ι x ∈ W.1
  have : s.σ.symm (ι x) = ι x := by
    rw [RingEquiv.symm_apply_eq, hfix]
  rw [this]

end

end G
end PadicSections
