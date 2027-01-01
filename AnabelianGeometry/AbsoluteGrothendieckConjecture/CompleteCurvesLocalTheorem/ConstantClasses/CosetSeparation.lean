import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.CosetStabiliser
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointMapFoxDerivatives
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_point_beta_eq_zero {X : Ctx p} {M : Mod X} (z : Pt M) (hC : ClassesOfPoint p) {a : M.B} (h : z.β a = 0) : a = 0 := by
  obtain ⟨c, hc, h1⟩ := (hC X M z).2.1
  have := h1 a
  rw [h, norm_zero] at this
  exact norm_le_zero_iff.mp (le_of_mul_le_mul_left (by simpa using this) hc)

theorem exists_add_sum_eq_beta_of_eqv_zero {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1) (hσ : t.y.σ = 1)
    {x : z.G.CC} (h : Eqv z1.β 0 (t.map x)) : ∃ b, x + ∑ j, z.G.θ j * z.G.io (t.a j) = z.β b := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b, rfl⟩ := t.y.q.surjective b
  have h1 : chi p t.y.σ = 1 := by simp [hσ, chi]
  refine ⟨b, t.γ.injective ?_⟩
  rw [Tr.map, h1, map_one, one_mul, zero_add] at hb
  rw [hb]
  simp only [Pt.β, t.lat.2.2, h1, one_mul, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem form_sub₃ {h : ℕ} (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) : form c (a - b) = form c a - form c b := by
  simp only [form, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem eq_of_form_eq₃ {X : Ctx p} {M : Mod X} (z : Pt M) (hC : ClassesOfPoint p) {a b : M.B}
    (h : ∀ j, form (z.c j) a = form (z.c j) b) : a = b :=
  sub_eq_zero.mp (eq_zero_of_point_beta_eq_zero z hC (by simp [Pt.β, form_sub₃, h]))

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
