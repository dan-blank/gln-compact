import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.CosetSeparation
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.CosetStabiliser
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_point_beta_eq_zero_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hC : ClassesOfPointAtEveryPrime p) {a : M.B} (h : z.β a = 0) : a = 0 := by
  obtain ⟨c, hc, h1⟩ := (hC X M z).2.1
  have := h1 a
  rw [h, norm_zero] at this
  exact norm_le_zero_iff.mp (le_of_mul_le_mul_left (by simpa using this) hc)

theorem exists_add_sum_eq_beta_of_eqv_zero_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1) (hσ : t.y.σ = 1)
    {x : z.G.CC} (h : Eqv z1.β 0 (t.map x)) : ∃ b, x + ∑ j, z.G.θ j * z.G.io (t.a j) = z.β b := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b, rfl⟩ := t.y.q.surjective b
  have h1 : chi p t.y.σ = 1 := by simp [hσ, chi]
  refine ⟨b, t.γ.injective ?_⟩
  rw [TrAtEveryPrime.map, h1, map_one, one_mul, zero_add] at hb
  rw [hb]
  simp only [PtAtEveryPrime.β, t.lat.2.2, h1, one_mul, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eq_of_form_eq₃_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hC : ClassesOfPointAtEveryPrime p) {a b : M.B}
    (h : ∀ j, form (z.c j) a = form (z.c j) b) : a = b :=
  sub_eq_zero.mp (eq_zero_of_point_beta_eq_zero_atEveryPrime z hC (by simp [PtAtEveryPrime.β, form_sub₃, h]))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
