import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.Coordinates
import AnabelianGeometry.Foundations.Curves.KummerChains.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.KummerRootOfUniformizer

noncomputable section

namespace PadicSections
namespace G
namespace ChainFieldPlaceByValue

theorem val_eval {k T : Type} [Field k] [Field T] (O : ValuationSubring T) (φ : k →+* T)
    (hφ : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) (y : T) (c : k)
    (hy : O.valuation (y - φ c) < 1) (P : Polynomial k) (hP : P ≠ 0) :
    O.valuation (P.eval₂ φ y) = O.valuation (y - φ c) ^ (P.rootMultiplicity c) := by
  set m := P.rootMultiplicity c
  set P1 := P /ₘ (Polynomial.X - Polynomial.C c) ^ m
  have hdec : P = (Polynomial.X - Polynomial.C c) ^ m * P1 :=
    (Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P c).symm
  have hP1 : P1.eval c ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero c hP
  have e1 : P.eval₂ φ y = (y - φ c) ^ m * P1.eval₂ φ y := by
    conv_lhs => rw [hdec]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  have hu : O.valuation (P1.eval₂ φ y) = 1 := by
    have hφO : ∀ c : k, φ c ∈ O := fun c => by
      by_cases hc : c = 0
      · rw [hc, map_zero]; exact O.zero_mem
      · exact (O.valuation_le_one_iff _).1 (hφ c hc).le
    have hyO : y ∈ O := by
      have h1 : y = (y - φ c) + φ c := by ring
      rw [h1]
      exact O.add_mem _ _ ((O.valuation_le_one_iff _).1 hy.le) (hφO c)
    let φO : k →+* O := φ.codRestrict O.toSubring hφO
    let yO : O := ⟨y, hyO⟩
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub yO (φO c) (P1.map φO)
    have hcoe : ∀ x : O, (((P1.map φO).eval x : O) : T) = P1.eval₂ φ (x : T) := by
      intro x
      rw [Polynomial.eval_map]
      have := Polynomial.hom_eval₂ P1 φO O.subtype x
      have e : O.subtype.comp φO = φ := RingHom.ext fun _ => rfl
      rw [e] at this
      exact this
    have hq' : P1.eval₂ φ y - φ (P1.eval c) = (y - φ c) * (q : T) := by
      have := congrArg (fun x : O => (x : T)) hq
      simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at this
      rw [hcoe, hcoe] at this
      change P1.eval₂ φ y - P1.eval₂ φ (φ c) = (y - φ c) * (q : T) at this
      have e : P1.eval₂ φ (φ c) = φ (P1.eval c) := by
        rw [Polynomial.eval₂_at_apply]
      rw [e] at this
      exact this
    have hc1 := hφ _ hP1
    have hlt : O.valuation (P1.eval₂ φ y - φ (P1.eval c)) < O.valuation (φ (P1.eval c)) := by
      rw [hq', map_mul, hc1]
      calc O.valuation (y - φ c) * O.valuation (q : T) ≤ O.valuation (y - φ c) :=
            mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 q.2)
        _ < 1 := hy
    have e2 : P1.eval₂ φ y = φ (P1.eval c) + (P1.eval₂ φ y - φ (P1.eval c)) := by ring
    rw [e2, add_comm, Valuation.map_add_eq_of_lt_right _ hlt, hc1]
  rw [e1, map_mul, map_pow, hu, mul_one]

theorem mem_iff {k T : Type} [Field k] [Field T] (O : ValuationSubring T) (φ : k →+* T)
    (hφ : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) (y : T) (c : k)
    (hy : O.valuation (y - φ c) < 1) (hy0 : y - φ c ≠ 0) (P Q : Polynomial k) (hP : P ≠ 0)
    (hQ : Q ≠ 0) :
    P.eval₂ φ y / Q.eval₂ φ y ∈ O ↔ Q.rootMultiplicity c ≤ P.rootMultiplicity c := by
  have hg0 : 0 < O.valuation (y - φ c) :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 hy0))
  rw [← O.valuation_le_one_iff, map_div₀, val_eval O φ hφ y c hy P hP, val_eval O φ hφ y c hy Q hQ,
    div_le_one₀ (pow_pos hg0 _)]
  exact pow_le_pow_iff_right_of_lt_one₀ hg0 hy

end ChainFieldPlaceByValue

end G
end PadicSections
