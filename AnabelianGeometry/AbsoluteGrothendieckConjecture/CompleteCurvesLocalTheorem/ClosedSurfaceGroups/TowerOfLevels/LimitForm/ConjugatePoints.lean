import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.ClassesAtPoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.DetectingSubgroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.ScalingLemmas

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Pt Tr TransportPreservesMultiplicity)
open AbsoluteGrothendieck.L0 (Eqv chi form)
open AbsoluteGrothendieck.LevelTower.Dc (form_single_one₇)
open AbsoluteGrothendieck.LevelTower.Nl (chi_absGalois_ne_zero)
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl
variable {X X1 : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} {M1 : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1)

def transportFormMatrix : Matrix (Fin (M1.d + 1)) (Fin (M.d + 1)) z1.G.CC := t.N.map z1.G.io
def transportLatticeMatrix₂ : Matrix (Fin M1.h) (Fin M.h) z1.G.CC := Matrix.of fun i i0 => z1.G.zp (t.y.q (Pi.single i0 1) i)

theorem io_chi_ne_zero₂ : z1.G.io (chi p t.y.σ) ≠ 0 := (map_ne_zero _).2 (chi_absGalois_ne_zero _)

theorem exists_left_inverse_transportFormMatrix : ∃ N' : Matrix (Fin (M.d + 1)) (Fin (M1.d + 1)) z1.G.CC, N' * transportFormMatrix t = 1 := by
  obtain ⟨N', -, -, h⟩ := t.lat.2.1
  exact ⟨N'.map z1.G.io, by rw [transportFormMatrix, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]⟩

theorem exists_left_inverse_transportLatticeMatrix : ∃ Q' : Matrix (Fin M.h) (Fin M1.h) z1.G.CC, Q' * transportLatticeMatrix₂ t = 1 := by
  refine ⟨(LinearMap.toMatrix' t.y.q.symm.toLinearMap).map z1.G.zp, ?_⟩
  have : transportLatticeMatrix₂ t = (LinearMap.toMatrix' t.y.q.toLinearMap).map z1.G.zp := by
    ext i j
    simp [transportLatticeMatrix₂, LinearMap.toMatrix'_apply]
  rw [this, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
  simp

theorem beta_transport_eq_chi_mul (a : M.B) : z1.β (t.y.q a) = z1.G.io (chi p t.y.σ) * t.γ (z.β a) := by
  simp only [Pt.β, t.lat.2.2, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem transport_map_add_beta₄ (x : z.G.CC) (a : M.B) : t.map (x + z.β a) = t.map x + z1.β (t.y.q a) := by
  simp only [Tr.map, beta_transport_eq_chi_mul, map_add]
  ring

theorem transport_map_injective₂ : Function.Injective t.map := fun x y h =>
  add_right_cancel (t.γ.injective (mul_left_cancel₀ (io_chi_ne_zero₂ t) h))

theorem transport_map_surjective₂ : Function.Surjective t.map := fun y =>
  ⟨t.γ.symm ((z1.G.io (chi p t.y.σ))⁻¹ * y) - ∑ j, z.G.θ j * z.G.io (t.a j), by
    rw [Tr.map, sub_add_cancel, RingEquiv.apply_symm_apply, mul_inv_cancel_left₀ (io_chi_ne_zero₂ t)]⟩

theorem eqv_transport_map_iff₂ (x x' : z.G.CC) : Eqv z1.β (t.map x) (t.map x') ↔ Eqv z.β x x' :=
  ⟨fun ⟨b, h⟩ => ⟨t.y.q.symm b, transport_map_injective₂ t (by rw [transport_map_add_beta₄, LinearEquiv.apply_symm_apply, h])⟩,
    fun ⟨a, h⟩ => ⟨t.y.q a, by rw [h, transport_map_add_beta₄]⟩⟩

theorem form_transportLatticeMatrix_mulVec (η : Fin M.h → z.G.CC) (j : Fin (M1.d + 1)) :
    z1.G.frm (z1.c j) (transportLatticeMatrix₂ t *ᵥ fun i => t.γ (η i)) =
      z1.G.io (chi p t.y.σ) * (transportFormMatrix t *ᵥ fun j' => t.γ (z.G.frm (z.c j') η)) j := by
  have h : ∀ i0, ∑ i, z1.G.io (z1.c j i) * z1.G.zp (t.y.q (Pi.single i0 1) i) =
      z1.G.io (chi p t.y.σ) * ∑ j', z1.G.io (t.N j j') * t.γ (z.G.io (z.c j' i0)) := fun i0 => by
    have := congrArg z1.G.io (t.lat.2.2 j (Pi.single i0 1))
    simp only [form_single_one₇, map_mul, map_sum, ← t.mapEmbeddingEqSmul] at this
    rw [← this, form, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]; rfl
  simp only [AbsoluteGrothendieck.L0.GaussField₂.frm, Matrix.mulVec, dotProduct, transportLatticeMatrix₂, transportFormMatrix, Matrix.of_apply, Matrix.map_apply, Finset.mul_sum,
    map_sum, map_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  have := congrArg (· * t.γ (η i0)) (h i0)
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc] at this
  exact this

variable (hT : TransportPreservesMultiplicity p)
include hT

omit hT in
theorem eq_zero_of_transport_mul_eq_zero (η : Matrix (Fin M.h) (Fin (M.d + 1)) z.G.CC) (h : transportLatticeMatrix₂ t * η.map t.γ * (transportFormMatrix t)ᵀ = 0) : η = 0 := by
  obtain ⟨N', h1⟩ := exists_left_inverse_transportFormMatrix t
  obtain ⟨Q', h2⟩ := exists_left_inverse_transportLatticeMatrix t
  have := congrArg (fun m => Q' * m * N'ᵀ) h
  simp only [← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul] at this
  rw [Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one] at this
  ext i k
  exact (map_eq_zero t.γ).1 (congrFun (congrFun this i) k)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
