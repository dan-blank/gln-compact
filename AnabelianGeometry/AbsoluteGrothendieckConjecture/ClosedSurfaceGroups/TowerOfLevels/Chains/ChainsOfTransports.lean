import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.ZeroExponentPoints
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.ClassesAtPoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.FormDetection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Towers.PointLemmas

open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Pt)
open AbsoluteGrothendieck.L0 (Eqv)


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  Filter Topology Matrix
noncomputable section
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem cl_eqv_symm {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X} (z : Pt M) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨0 - a, by rw [cl_beta_sub, cl_beta_zero]; ring⟩

theorem cl_eqv_trans {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X} (z : Pt M) {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) :
    Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [cl_beta_add]; ring⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cl


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Step)
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M M' : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')

theorem cl_q_conj {v : X.F} (hv : v ∈ M.V) (y : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Sym M M) (hy : y.Conj v) (a : M.B) : y.q a = a := by
  obtain ⟨w, hw, rfl⟩ := exists_ab_eq_lattice_element M a
  rw [← y.hq w hw, hy.2 w hw, ab_conj_eq M hv hw]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cl


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (ClassesOfPoint)
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem cl_eq_eqv {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X} (z : Pt M) {w u : z.G.CC} {c c' a : M.B}
    (h : w + z.β c' = u + z.β c + z.β a) : Eqv z.β u w :=
  ⟨c + a - c', by rw [cl_beta_sub, cl_beta_add]; linear_combination h⟩

theorem cl_fix {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X} (z : Pt M) {x u : z.G.CC} (δ : z.G.De) {n : M.B}
    (h1 : Eqv z.β x (δ.1 x)) (h2 : u = δ.1 x + z.β n) : Eqv z.β x u := cl_eqv_trans z h1 ⟨n, h2⟩

theorem cl_cg (hI : ClassesOfPoint p) {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X} (z : Pt M) {x u : z.G.CC} (δ : z.G.De) (k : ℕ)
    {c c' a b n : M.B} (h : x + z.β c' = u + z.β c + z.β ((p : ℤ_[p]) ^ k • a)) (h1 : Eqv z.β x (δ.1 x))
    (h2 : u = δ.1 x + z.β n) (h3 : ∀ i, (p : ℤ_[p]) ^ k ∣ z.P x δ i - b i) (i : Fin M.h) :
    (p : ℤ_[p]) ^ k ∣ c' i - (c + b + n) i := by
  have hP : z.β (z.P x δ) = δ.1 x - x := by
    obtain ⟨d, hd⟩ := h1
    exact Classical.epsilon_spec (p := fun a => z.β a = δ.1 x - x) ⟨d, by rw [hd]; ring⟩
  have e : c' = z.P x δ + n + c + (p : ℤ_[p]) ^ k • a := cl_beta_inj hI z (by
    rw [cl_beta_add, cl_beta_add, cl_beta_add, hP]
    linear_combination h + h2)
  obtain ⟨d, hd⟩ := h3 i
  refine ⟨d + a i, ?_⟩
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hd

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cl
