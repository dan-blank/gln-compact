import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
open Matrix Filter Topology
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {R : Type} [NormedCommRing R] [CompleteSpace R] {n : ℕ}
open Classical in
def toGL (b : Matrix (Fin n) (Fin n) R) : GL (Fin n) R := if h : IsUnit b then h.unit else 1
theorem toGL_val {b : Matrix (Fin n) (Fin n) R} (h : IsUnit b) : (toGL b).val = b := by simp [toGL, h]
theorem toGL_coe (a : GL (Fin n) R) : toGL a.val = a := Units.ext (toGL_val a.isUnit)
theorem toGL_not {b : Matrix (Fin n) (Fin n) R} (h : ¬ IsUnit b) : toGL b = 1 := by simp [toGL, h]
theorem unit_open : IsOpen {b : Matrix (Fin n) (Fin n) R | IsUnit b} := by
  simp only [Matrix.isUnit_iff_isUnit_det]
  exact Units.isOpen.preimage (continuous_id.matrix_det)
theorem inv_contAt {b : Matrix (Fin n) (Fin n) R} (h : IsUnit b) : ContinuousAt (fun c : Matrix (Fin n) (Fin n) R => c⁻¹) b := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).1 h
  exact continuousAt_matrix_inv _ (hu ▸ NormedRing.inverse_continuousAt u)
theorem toGL_contAt {b : Matrix (Fin n) (Fin n) R} (h : IsUnit b) : ContinuousAt toGL b := by
  rw [gl_closedEmb.isInducing.continuousAt_iff]
  refine (continuousAt_id.prodMk (inv_contAt h)).congr ?_
  filter_upwards [unit_open.mem_nhds h] with c hc
  simp only [Function.comp, id, Matrix.coe_units_inv, toGL_val hc]
def Cell (n : ℕ) (R : Type) [CommRing R] : Set (Sp n R) := {g | IsUnit g.val.toBlocks₂₁}
def piC (g : Sp n R) : Matrix (Fin n) (Fin n) R := (g.val.toBlocks₂₁)⁻¹ * g.val.toBlocks₂₂
def openCellLeviPart (g : Sp n R) : GL (Fin n) R := invTranspose (toGL (-g.val.toBlocks₂₁))
end SymplecticTransfer.E5
