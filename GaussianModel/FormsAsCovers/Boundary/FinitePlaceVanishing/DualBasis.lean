import GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.Tube
import GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas
import GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.AdelicFrames

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.𝔸 Grand.Chain Set Filter Topology Half NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global
open FormsAsCovers.Tube hiding fibre
open scoped Matrix
variable {n M N : ℕ} {c d : Chain n} {w s : ℝ} {x y : Global.Frame n} {u : Fin n → 𝔸} {v : Fin n → ℤ}

@[fun_prop] theorem continuous_adelic : Continuous (adelic (n := n)) := by
  have h : Continuous fun x : Global.Frame n => (adelic x).1 := continuous_matrix fun i j => by simp only [adelic_apply]; fun_prop
  exact Units.continuous_iff.2 ⟨h, by simpa only [Function.comp_def, map_inv] using h.comp continuous_inv⟩

instance instCompactSpaceGeneralLinearGroupFinSubtype𝔸fMemSubringZhat : CompactSpace (GL (Fin n) Zhat) :=
  have : CompactSpace Zhat := isCompact_iff_compactSpace.1 isCompact_Zhat
  have : CompactSpace (Matrix (Fin n) (Fin n) Zhat) := inferInstanceAs (CompactSpace (_ → _ → _))
  inferInstance

def density (g : GL (Fin n) ℝ) : ℝ := |g.1.det|⁻¹

theorem density_pos (g : GL (Fin n) ℝ) : 0 < density g := inv_pos.2 (abs_pos.2 g.det_ne_zero)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

def turn (y : Global.Frame n) : GL (Fin n) 𝔸 := (dualGL (ratGL (Tube.coords n).mat * adelic y))⁻¹ * twist n

@[fun_prop] theorem continuous_turn : Continuous fun y : Global.Frame n => turn y := 
  have c : Continuous fun a : GL (Fin n) 𝔸 => dualGL a := Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
  (c.comp (continuous_const.mul continuous_adelic)).inv.mul continuous_const

variable (n) in
def cov (i : Fin (frank n)) : Fin n → ℤ := (Tube.coords n).covec (Pi.single i 1)

def dual (y : Global.Frame n) (i : Fin (frank n)) : Fin n → 𝔸 := (turn y)⁻¹.1 *ᵥ diag (cov n i)

abbrev sight (c : Chain n) (y : Global.Frame n) : Chain n := look (view c 1) y

theorem sight_eq : sight c y = (ratGL (Tube.coords n).mat * adelic y)⁻¹ • c := by simp [sight, look, view, mul_smul]

@[simp] theorem zp_auxiliary_chain_eq : (sight c y).zp N = c.zp N := by rw [sight_eq, smul_fibreWeight]

def Narrow (w : ℝ) (Y : Set (GL (Fin n) ℝ)) : Prop :=
  ∃ D : ℕ, D ≠ 0 ∧ ∃ R > 0, D * (R * w) < 1 ∧ ∀ y : Global.Frame n, y.1 ∈ Y → Tame D R (turn y) ∧ Tame D R (turn y)⁻¹

variable {Y : Set (GL (Fin n) ℝ)}

variable (hw : 0 < w) (nar : Narrow w Y)
include hw nar

end FormsAsCovers.Boundary.FinitePlaceVanishing
