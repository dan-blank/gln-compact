import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.TaylorExpansion.RingHom
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.RestrictedConnection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Evaluation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Norm

namespace AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion MvPowerSeries Filter Topology

noncomputable section

section General

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def charEvalAtZero (χ : AddChar (padicRationalSpace p S.h) Cp) : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* Cp :=
  (constantCoeff (σ := Fin S.g) (R := Cp)).comp (groupRingTaylorHom S χ)

theorem charEvalAtZero_single (χ : AddChar (padicRationalSpace p S.h) Cp) (a : padicRationalSpace p S.h) (f : S.PS) :
    charEvalAtZero S χ (AddMonoidAlgebra.single a f) = χ a * constantCoeff f := by
  rw [charEvalAtZero, RingHom.comp_apply, groupRingTaylorHom_single, map_mul, map_mul, constantCoeff_C,
    AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_expLin, mul_one]

theorem charEvalAtZero_le (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ1 : ∀ a, ‖χ a‖ ≤ 1)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) (hy : ∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) :
    ‖charEvalAtZero S χ y‖ ≤ S.repNorm y := by
  have hC : 0 ≤ S.repNorm y :=
    (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.gauss_nn' S (y.coeff 0)).trans (le_ciSup (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.repNorm_bdd S y) 0)
  have hsum : charEvalAtZero S χ y = ∑ a ∈ y.coeff.support, χ a * constantCoeff (y.coeff a) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single y]
    rw [map_finsuppSum]
    simp only [Finsupp.sum, charEvalAtZero_single]
  rw [hsum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun a _ => ?_
  rw [norm_mul]
  calc ‖χ a‖ * ‖constantCoeff (y.coeff a)‖ ≤ 1 * ‖constantCoeff (y.coeff a)‖ :=
        mul_le_mul_of_nonneg_right (hχ1 a) (norm_nonneg _)
    _ = ‖constantCoeff (y.coeff a)‖ := one_mul _
    _ ≤ S.gauss (y.coeff a) := AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_le_gauss S _ (hy a)
    _ ≤ S.repNorm y := le_ciSup (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.repNorm_bdd S y) a

theorem taylorConstCoeffAtChar_mk (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    constantCoeff (ainfTaylorHom S χ hχ (Ideal.Quotient.mk _ y)) = charEvalAtZero S χ y := by
  rw [ainfTaylorHom, Ideal.Quotient.lift_mk]
  rfl

theorem ev_le_qnorm (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1)
    (hχ1 : ∀ a, ‖χ a‖ ≤ 1) (z : S.Ainf) (hz : z ∈ (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.representativeRingHom S).range) :
    ‖constantCoeff (ainfTaylorHom S χ hχ z)‖ ≤ S.qnorm z := by
  obtain ⟨y', rfl⟩ := hz
  unfold W4Base.qnorm
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ y = AbsoluteGrothendieck.LeafBundles.LeafBundleExample.representativeRingHom S y'} :=
    ⟨⟨AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (S.PolydiscTateAlgebra ⊤).subtype y', fun a => by simp, rfl⟩⟩
  refine le_ciInf fun y => ?_
  have e : constantCoeff (ainfTaylorHom S χ hχ (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.representativeRingHom S y')) = charEvalAtZero S χ y.1 := by
    rw [← taylorConstCoeffAtChar_mk S χ hχ, y.2.2]
  rw [e]
  exact charEvalAtZero_le S χ hχ1 y.1 y.2.1

theorem norm_constantCoeff_ainfTaylorHom_le_snorm (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1)
    (hχ1 : ∀ a, ‖χ a‖ ≤ 1) (n : ℕ) (x : S.Ainf) (hx : x ∈ S.A n ⊤) :
    ‖constantCoeff (ainfTaylorHom S χ hχ x)‖ ≤ S.snorm x := by
  unfold W4Base.snorm
  refine le_ciInf fun k => ?_
  have hk : x ^ (k + 1) ∈ (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.representativeRingHom S).range :=
    AbsoluteGrothendieck.LeafBundles.LeafBundleExample.A_le_range_representativeRingHom S n (pow_mem hx _)
  have h1 := ev_le_qnorm S χ hχ hχ1 _ hk
  rw [map_pow, map_pow, norm_pow] at h1
  have hk0 : (k + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero k
  have e : (1 : ℝ) / ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ := by push_cast; ring
  rw [e]
  calc ‖constantCoeff (ainfTaylorHom S χ hχ x)‖ =
        (‖constantCoeff (ainfTaylorHom S χ hχ x)‖ ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) hk0).symm
    _ ≤ S.qnorm (x ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)

end General

section PhiEv

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ) (χ : AddChar (padicRationalSpace p (rankOneBaseCp p).h) ℂ_[p])
  (hχ : ∀ t ∈ (rankOneBaseCp p).T, χ t = 1)
include hχ

instance subsingleton_fin_rankOneBaseCp_g : Subsingleton (Fin (rankOneBaseCp p).g) := by
  show Subsingleton (Fin 1); infer_instance

end PhiEv

end

end AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm
