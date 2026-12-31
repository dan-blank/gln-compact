import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic
import AbcConjecture.Foundations.HadamardValuedLattices.GradedLimit.ConeRigidity

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

section
variable {Y : Type v} [MetricSpace Y] [Hadamard Y] [HCone Y]
theorem cone_inner_add_swap {V x y : Y} (h : ip V (x ⊞₂ y) = ip V x + ip V y) : ip y (x ⊞₂ V) = ip y x + ip y V := by
  refine le_antisymm ?_ (coneInner_box_superadditive _ _ _)
  have a := dist_sq_eq (x ⊞₂ V) (y ⊞₂ V)
  rw [dist_box_of_inner_add h, dist_sq_eq, nrm_box_sq, nrm_box_sq] at a
  have b := coneInner_box_superadditive (x ⊞₂ V) y V
  have c := coneInner_box_superadditive V x V
  rw [coneInner_self, coneInner_comm V, coneInner_comm V] at c
  rw [coneInner_comm y, coneInner_comm y x]
  linarith
theorem inner_boxAdd_of_orthogonal {C C' : Set Y} (hC : IsClosedUnderAddSmul C) (h : ∀ x ∈ C, ∀ y ∈ C', ip x y = 0) {x x' y} (hx : x ∈ C) (hx' : x' ∈ C)
    (hy : y ∈ C') : ip x' (x ⊞₂ y) = ip x' x := by
  rw [cone_inner_add_swap, h x' hx' y hy, add_zero]
  rw [coneInner_comm, coneInner_comm y, coneInner_comm y, h _ (hC.box hx hx') y hy, h x hx y hy, h x' hx' y hy, add_zero]
theorem cone_inner_add_add_of_orthogonal {C C' : Set Y} (hC : IsClosedUnderAddSmul C) (hC' : IsClosedUnderAddSmul C') (h : ∀ x ∈ C, ∀ y ∈ C', ip x y = 0) {x x' y y'} (hx : x ∈ C)
    (hx' : x' ∈ C) (hy : y ∈ C') (hy' : y' ∈ C') : ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' := by
  have s : ∀ {x y y'}, x ∈ C → y ∈ C' → y' ∈ C' → ip y' (x ⊞₂ y) = ip y' y := fun a b c => by
    rw [box_comm]; exact inner_boxAdd_of_orthogonal hC' (fun y b x a => (coneInner_comm _ _).trans (h x a y b)) b c a
  have xx := hC.box hx hx'
  have n : nrm (x' ⊞₂ (x ⊞₂ y)) ^ 2 = nrm ((x ⊞₂ x') ⊞₂ y) ^ 2 := by
    rw [nrm_box_sq, nrm_box_sq, nrm_box_sq, nrm_box_sq, inner_boxAdd_of_orthogonal hC h hx hx' hy, h _ xx y hy, h x hx y hy, coneInner_comm x']
    ring
  have e : (x ⊞₂ x') ⊞₂ y = x' ⊞₂ (x ⊞₂ y) := eq_box ((sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 n).ge (by
    have a := coneInner_box_superadditive ((x ⊞₂ x') ⊞₂ y) x y
    have b := coneInner_box_superadditive x x x'
    have c := coneInner_box_superadditive x' x x'
    rw [coneInner_comm _ x, coneInner_comm _ y, inner_boxAdd_of_orthogonal hC h xx hx hy, s xx hy hy, coneInner_self] at a
    rw [coneInner_self] at b c
    rw [n, nrm_box_sq, nrm_box_sq, h _ xx y hy, coneInner_comm _ x', coneInner_comm _ x', inner_boxAdd_of_orthogonal hC h xx hx' hy]
    rw [coneInner_comm x x'] at b
    linarith)
  rw [cone_inner_add_swap (by rw [← e, s xx hy hy', s hx hy hy', coneInner_comm y' x', h x' hx' y' hy', zero_add]), coneInner_comm _ x', coneInner_comm _ y',
    inner_boxAdd_of_orthogonal hC h hx hx' hy, s hx hy hy', coneInner_comm x', coneInner_comm y']
end

theorem prodStmt : PartsDef24.{v} := by
  intro Y _ _ _ C C' hC hC' h x hx x' hx' y hy y' hy'
  have p := @cone_inner_add_add_of_orthogonal Y _ _ _ C C' hC hC' h
  have xx := hC.box hx hx'
  have yy := hC'.box hy hy'
  refine ⟨?_, p hx hx' hy hy', ?_⟩
  · rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, p hx hx' hy hy', nrm_box_sq, nrm_box_sq, h x hx y hy, h x' hx' y' hy']
    ring
  · have n : nrm ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = nrm (x ⊞₂ x') ^ 2 + nrm (y ⊞₂ y') ^ 2 := by
      simp only [nrm_box_sq]
      rw [p hx hx' hy hy', h x hx y hy, h x' hx' y' hy']
      ring
    refine (eq_box ((sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 ?_).ge ?_).symm
    · rw [n, nrm_box_sq (x ⊞₂ x'), h _ xx _ yy]; ring
    · have k : ∀ a b : Y, nrm (a ⊞₂ b) ^ 2 ≤ ip (a ⊞₂ b) a + ip (a ⊞₂ b) b := fun a b => by
        have h₁ := coneInner_box_superadditive a a b
        have h₂ := coneInner_box_superadditive b a b
        rw [coneInner_self] at h₁ h₂
        rw [nrm_box_sq, coneInner_comm (a ⊞₂ b), coneInner_comm (a ⊞₂ b)]
        rw [coneInner_comm b a] at h₂
        linarith
      rw [n, p xx hx yy hy, p xx hx' yy hy']
      linarith [k x x', k y y']

end HeightLimitLattices
