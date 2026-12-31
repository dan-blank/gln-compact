import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.TwistedGroupRing
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.Exponential

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

structure twistedTateData (p : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] where
  norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹
  Λ : Type
  [instΛ : AddCommGroup Λ]
  ι : Type
  [instι : AddCommGroup ι]
  [instιF : Fintype ι]
  [instιD : DecidableEq ι]
  pr : Λ →+ ι
  rep : ι → Λ
  projRep : ∀ a, pr (rep a) = a
  rep_zero : rep 0 = 0
  σ : Type
  [instσF : Fintype σ]
  [instσD : DecidableEq σ]
  r : σ → ℝ
  r_pos : ∀ i, 0 < r i
  y : Λ →+ polyradiusTateAlgebra₂ K σ r
  y_small : ∀ t, pr t = 0 → mvPowerSeriesGaussNorm r (y t).val < expConvergenceRadius p

attribute [instance] twistedTateData.instΛ twistedTateData.instι twistedTateData.instιF twistedTateData.instιD
  twistedTateData.instσF twistedTateData.instσD

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharZero K] [CompleteSpace K] (D : twistedTateData p K)

instance twistedTateData.instPos : posPolyradius D.r := ⟨D.r_pos⟩

theorem twistedTateData.y_small' (t : D.Λ) (ht : D.pr t = 0) : ‖D.y t‖ < expConvergenceRadius p := D.y_small t ht

abbrev twistedTateData.TwistedTateAmbientAlgebra := polyradiusTateAlgebra₂ K D.σ D.r

def twistedTateData.dl (a b : D.ι) : D.Λ := D.rep a + D.rep b - D.rep (a + b)

theorem twistedTateData.pr_dl_eq_zero (a b : D.ι) : D.pr (D.dl a b) = 0 := by
  unfold twistedTateData.dl
  rw [map_sub, map_add, D.projRep, D.projRep, D.projRep, sub_self]

theorem twistedTate_bexp_zero : tateAlgebrasDef1 (K := K) (0 : D.TwistedTateAmbientAlgebra) = 1 := by
  unfold tateAlgebrasDef1
  rw [tsum_eq_single 0 (fun k hk => by rw [zero_pow hk, smul_zero])]
  simp

theorem dl_zero_left (b : D.ι) : D.dl 0 b = 0 := by
  unfold twistedTateData.dl
  rw [D.rep_zero, zero_add, zero_add, sub_self]

theorem twistedTate_dl_comm (a b : D.ι) : D.dl a b = D.dl b a := by
  unfold twistedTateData.dl
  rw [add_comm (D.rep a), add_comm a b]

theorem dl_cocycle_identity (a b d : D.ι) :
    D.dl a b + D.dl (a + b) d = D.dl b d + D.dl a (b + d) := by
  unfold twistedTateData.dl
  rw [add_assoc a b d]
  abel

theorem exp_mul_of_pr_eq_zero (s t : D.Λ) (hs : D.pr s = 0) (ht : D.pr t = 0) :
    tateAlgebrasDef1 (K := K) (D.y s) * tateAlgebrasDef1 (K := K) (D.y t) = tateAlgebrasDef1 (K := K) (D.y (s + t)) := by
  rw [map_add, tateAlgebras_lemma1 p D.norm_p _ _ (D.y_small' s hs) (D.y_small' t ht)]

def twistedTateData.expTwoCocycle : symmetricTwoCocycle D.ι D.TwistedTateAmbientAlgebra where
  c a b := tateAlgebrasDef1 (K := K) (D.y (D.dl a b))
  comm a b := by
    change tateAlgebrasDef1 (K := K) (D.y (D.dl a b)) = tateAlgebrasDef1 (K := K) (D.y (D.dl b a))
    rw [twistedTate_dl_comm D a b]
  zero b := by
    change tateAlgebrasDef1 (K := K) (D.y (D.dl 0 b)) = 1
    rw [dl_zero_left D b, map_zero, twistedTate_bexp_zero D]
  assoc a b d := by
    change tateAlgebrasDef1 (K := K) (D.y (D.dl a b)) * tateAlgebrasDef1 (K := K) (D.y (D.dl (a + b) d)) =
      tateAlgebrasDef1 (K := K) (D.y (D.dl b d)) * tateAlgebrasDef1 (K := K) (D.y (D.dl a (b + d)))
    rw [exp_mul_of_pr_eq_zero D _ _ (D.pr_dl_eq_zero a b) (D.pr_dl_eq_zero (a + b) d),
      exp_mul_of_pr_eq_zero D _ _ (D.pr_dl_eq_zero b d) (D.pr_dl_eq_zero a (b + d)), dl_cocycle_identity D a b d]

theorem twistedTateData.norm_coc_c_le_one (a b : D.ι) : ‖D.expTwoCocycle.c a b‖ ≤ 1 :=
  (tateAlgebras_lemma6 p D.norm_p _ (D.y_small' _ (D.pr_dl_eq_zero a b))).le

instance twistedTateData.instFact : Fact (∀ a b, ‖D.expTwoCocycle.c a b‖ ≤ 1) := ⟨D.norm_coc_c_le_one⟩

abbrev twistedTateData.R := twistedGroupRing D.expTwoCocycle

def twistedTateData.u (b : D.Λ) : D.R :=
  twistedGroupRing.single D.expTwoCocycle (D.pr b) (tateAlgebrasDef1 (K := K) (D.y (b - D.rep (D.pr b))))

def twistedTateData.der (DΩ : D.TwistedTateAmbientAlgebra →+ D.TwistedTateAmbientAlgebra) (β : D.Λ →+ D.TwistedTateAmbientAlgebra) : D.R →+ D.R :=
  twistedGroupRing.der D.expTwoCocycle DΩ (fun a => β (D.rep a))

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
