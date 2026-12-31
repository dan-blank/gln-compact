module

public import AbcConjecture.Foundations.JetTheory.TripodFiberFormula
public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount
public import AbcConjecture.Foundations.Places.VariableFiltrationPartyModel
import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount.Means

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

section HarderNarasimhanInequalities
open AbcFoundations.JetTheory HCone
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem curve_test (hM : M.mass = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → FiberFiltration M) (h0 : ∀ v, (a v).mean = 0 ∧ (r v).mean = 0 ∧ (q v).mean = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (HCone.nrm (hInf p N' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • hInf p N' q v) * HCone.nrm (hInf p N' q s) +
        ∑ t ∈ N', HCone.ip (q t) (r v)) -
      HCone.nrm (hInf p N' q s) * (∑ t ∈ N', HCone.nrm (q t) - HCone.nrm (hInf p N' q s)) ≤
    HCone.ip (hInf p N (fun v => a v ⊞₂ r v) s) (hInf p N' q s) := by
  have hg := isHarderNarasimhan_strongCurve p N' q
  have hh := isHarderNarasimhan_strongCurve p N fun v => a v ⊞₂ r v
  have h3' : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := HarderNarasimhan.CurveFiltration.inner_le_inner_fiber (hC p N' q) (hC p N fun v => a v ⊞₂ r v) s
  rw [hC_fib, hC_fib] at h₂
  have comm : ∀ {X : Type} [MetricSpace X] [HCone X] (x y : X), HCone.ip x y = HCone.ip y x := fun x y => by
    unfold HCone.ip; rw [dist_comm]; ring
  have self : ∀ x : StrongCurve₂ p M, HCone.ip x x = HCone.nrm x ^ 2 := fun x => by unfold HCone.ip; simp
  rw [← nrm_hC]
  have hdg : (hC p N' q).dg ≤ HCone.nrm (hC p N' q) * (∑ t ∈ N', HCone.nrm (q t) - HCone.nrm (hC p N' q)) := by
    have e := hg.eq
    have : ∑ t ∈ N', HarderNarasimhan.CurveFiltration.con t (q t) (hC p N' q) ≤ ∑ t ∈ N', HCone.nrm (hC p N' q) * HCone.nrm (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := HarderNarasimhan.CurveFiltration.con_lip (hC p N' q) t (q t) 0
        rw [HarderNarasimhan.CurveFiltration.con_zero_left] at this
        unfold HCone.nrm at *
        linarith
    unfold HarderNarasimhan.CurveFiltration.Deg at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have hv : ∀ v ∈ N, HCone.nrm (hC p N' q) ^ 2 / ξ - dist (a v) (ξ⁻¹ • hInf p N' q v) * HCone.nrm (hC p N' q) +
      ∑ t ∈ N', HCone.ip (q t) (r v) ≤ HarderNarasimhan.CurveFiltration.con v (a v ⊞₂ r v) (hC p N' q) := fun v hv => by
    have c₁ := strongCurve_contact_bound p N' q (by omega) (Finset.disjoint_left.1 hd hv) ξ hξ hξ0 (hC p N' q)
    have c₂ := HarderNarasimhan.CurveFiltration.con_lip (hC p N' q) v (ξ⁻¹ • hInf p N' q v) (a v)
    have c₃ := HarderNarasimhan.CurveFiltration.con_box (hC p N' q) v (a v) (r v)
    have c₄ := hg.le (HarderNarasimhan.CurveFiltration.cst _ (r v)) (by unfold HarderNarasimhan.CurveFiltration.HasFiniteCurveDegree; rw [HarderNarasimhan.CurveFiltration.curveDegree_const]; simp)
    rw [HarderNarasimhan.CurveFiltration.Deg_cst] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum hv
  unfold HarderNarasimhan.CurveFiltration.Deg at h₁
  rw [comm (hInf p N _ s)]
  linarith

end HarderNarasimhanInequalities

end AbcFoundations.Heights
