import AbelianVarieties.ThetaFunctions.Algebraization.UniformizationDefs
import AbelianVarieties.ThetaFunctions.Algebraization.LawPart02
import AbelianVarieties.ThetaFunctions.Algebraization.PolynomialLemmas
import AbelianVarieties.ThetaFunctions.Algebraization.VarietyExists
import AbelianVarieties.ThetaFunctions.Algebraization.GroupStructure
import AbelianVarieties.ThetaFunctions.Polarisation.Law
import AbelianVarieties.ThetaFunctions.ThetaModels.Defs
import AbelianVarieties.ThetaFunctions.ThetaModel.CoordinateAction
import AbelianVarieties.ThetaFunctions.Algebraization.Torus
import AbelianVarieties.ThetaFunctions.Algebraization.ConjugatePoints
import AbelianVarieties.ThetaFunctions.Algebraization.UniformizationExponential

set_option linter.unusedSectionVars false
namespace ThetaUniformization.AlgebraizationOfTorus

open Five ThetaGeometricPoints ThetaAlgebraization ConjugateThetaModels AnalyticThetaSeries.K Matrix ThetaUniformization.K
variable {g : ℕ} {e : Qb →+* ℂ} {ε : ℚ → Qb} {L : Fld} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : RationalVectorPair (Fin g) → Qb} {Φ : Act L (Fin g)}

noncomputable def PeriodLattice₂ (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => per Ω (lat l)) fun l l' => by rw [ThetaTorsionValues.lat_add, per_add₂]).range

theorem vec_four_eq_mul_vq (h : ComplexPlaceModel e Ω c ε θ) (a : RationalVectorPair (Fin g)) (b : ThetaIndex (Fin g) 4) :
    AnalyticThetaSeries.K.vec 4 Ω (re a) b = c * e (thetaCoordinate₂ 4 ε θ a b) := by
  rw [← TorusPolarisation.T.ThetaPolarisationLaw.vq_theta_eq_vec, thetaCoordinate₂, thetaCoordinate₂, map_mul, h.ex, h.th, mul_left_comm]

theorem exists_hvec_four_eq_smul_vq (h : ComplexPlaceModel e Ω c ε θ) (a : RationalVectorPair (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    hvec 4 Ω (per Ω (re a)) = t • fun b => e (thetaCoordinate₂ 4 ε θ a b) := by
  have k := h.sg.vec_eq 4 (re a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (ex_ne_zero₂ _)) fun z : c = 0 => h.sg.vec_ne (m := 4) (by decide)
    four_ne_zero (re a) (funext fun b => by rw [vec_four_eq_mul_vq h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (ex_ne_zero₂ _)).2 k.symm).trans (Eq.trans (congrArg _ ?_) (mul_smul _ _ _).symm)⟩
  exact funext (vec_four_eq_mul_vq h a)

theorem tor_rat (h : InSiegelHalfSpace₂ Ω) (z : Fin g → ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ PeriodLattice₂ Ω) :
    ∃ a, per Ω (re a) = z := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := WAll.re_rat (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem tor (h : ComplexPlaceModel e Ω c ε θ) : Tor e (PeriodLattice₂ Ω) (hvec 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.exists_equiv
  obtain ⟨Λ, m, k⟩ := TorusPolarisation.T.exists_period_lattice_hvec_four h.sg
  obtain rfl : Λ = PeriodLattice₂ Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((PeriodLattice₂ Ω).comap (P : V (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.embeddedTorusImmersion, k.cpt, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := tor_rat h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := exists_hvec_four_eq_smul_vq h a
  exact ⟨t, _, ht⟩

end ThetaUniformization.AlgebraizationOfTorus
