import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part15
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.PointOverLargerField

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Filter Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
  {x a : F} {W : ValuationSubring F} {A : Subring F}
variable (p A) in
def ptM : Subring F where
  carrier := {z | ∃ c ≠ 0, algebraMap (Qb p) F c ∈ A ∧ algebraMap _ F c * z ∈ A}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := fun ⟨c, c0, c1, c2⟩ ⟨d, d0, d1, d2⟩ => ⟨c * d, mul_ne_zero c0 d0, map_mul (algebraMap _ F) c d ▸ ⟨mul_mem c1 d1, by convert mul_mem c2 d2 using 1; ring⟩⟩
  add_mem' := fun ⟨c, c0, c1, c2⟩ ⟨d, d0, d1, d2⟩ => ⟨c * d, mul_ne_zero c0 d0, map_mul (algebraMap _ F) c d ▸ ⟨mul_mem c1 d1, by convert add_mem (mul_mem d1 c2) (mul_mem c1 d2) using 1; ring⟩⟩
  neg_mem' := fun ⟨c, c0, c1, c2⟩ => ⟨c, c0, c1, by simpa using c2⟩
variable (p A) in
def ptR : Subring F := (integralClosure (ptM p A) F).toSubring
theorem pt_AM : A ≤ ptM p A := fun z m => ⟨1, one_ne_zero, by simpa using m⟩
theorem discSubring_le_discRing : ptM p A ≤ ptR p A := fun z m => isIntegral_algebraMap (x := (⟨z, m⟩ : ptM p A))
theorem le_discRing₂ : A ≤ ptR p A := pt_AM.trans discSubring_le_discRing
theorem pt_MU {U : Subring F} (l : A ≤ U) (c : ∀ c : Qb p, algebraMap _ F c ∈ U) : ptM p A ≤ U := fun z ⟨d, d0, _, d2⟩ => by
  simpa [d0] using mul_mem (c d⁻¹) (l d2)
theorem pt_sc (h : a ∈ ptR p A) : ∃ c ≠ 0, algebraMap (Qb p) F c ∈ A ∧ IsIntegral A (c • a) := by
  obtain ⟨_, ⟨m, c, c0, rfl⟩, i⟩ := d1_sc A (ptM p A) (A.toSubmonoid ⊓ (nonZeroDivisors (Qb p)).map (algebraMap (Qb p) F)) (fun _ m => m.1)
    (fun s ⟨c, c0, c1, c2⟩ => ⟨_, ⟨c1, c, mem_nonZeroDivisors_of_ne_zero c0, rfl⟩, c2⟩) h
  exact ⟨c, nonZeroDivisors.ne_zero c0, m, Algebra.smul_def c a ▸ i⟩
theorem pt_nrm {y : ℂ_[p]} (h : y ≠ 0) : ∃ c : Qb p, ‖c‖ = ‖y‖ := by
  obtain ⟨c, d⟩ := (UniformSpace.Completion.denseRange_coe (α := Qb p)).exists_dist_lt y (norm_pos_iff.2 h)
  rw [dist_comm, dist_eq_norm] at d
  refine ⟨c, (PadicComplex.norm_extends p c).symm.trans ?_⟩
  rw [← sub_add_cancel (c : ℂ_[p]) y, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm d.ne, max_eq_right d.le]
variable (p A W) in
def pointCondition (z : F → ℂ_[p]) : Prop := (∀ c : Qb p, z (algebraMap _ _ c) = c) ∧ (∀ a ∈ ptR p A, ∀ b ∈ ptR p A, z (a + b) = z a + z b ∧ z (a * b) = z a * z b) ∧ ∀ a ∈ A, W.valuation a < 1 → ‖z a‖ < 1
variable {z z' : F → ℂ_[p]}
def pointCondition.h (n : pointCondition p W A z) : ptR p A →+* ℂ_[p] := RingHom.mk' ⟨⟨fun a => z a, by simpa [PadicComplex.coe_eq] using n.1 1⟩, fun a b => (n.2.1 _ a.2 _ b.2).2⟩ fun a b => (n.2.1 _ a.2 _ b.2).1
variable (hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing L x W)
include hA
variable (pt : IsSpecialFibrePoint₂ p v W)
include pt
variable (gd : Gd v D L x) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (n : pointCondition p W A z)
include gd n
include vc
end ProPGrothendieck.CurveTowers.O
