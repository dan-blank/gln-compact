import GaussianModel.AllRanks.Limit.TameClasses
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Quotient

noncomputable section

namespace Grand.Limit

open Filter Topology

variable {n : ℕ} {P : Type} [Classes n P] {ι : Type*} {R : ι → ℝ}

theorem continuous_of_root_bound {E : Type*} [SeminormedAddCommGroup E] (f : E →+ Class P) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C * ‖x‖ ^ (root P : ℝ)⁻¹) :
    Continuous f := continuous_of_continuousAt_zero f <| by
  rw [ContinuousAt, map_zero]
  exact squeeze_zero_norm h (((continuous_norm.rpow_const fun _ => .inr (inv_root_pos P).le).const_mul C).tendsto' _ _ (by simp [(root_pos P).ne']))

variable (P) in
structure Banach where
  Index : Type
  gen : Index → Class P
  summable : Summable fun j => ‖gen j‖

namespace Banach

variable (B B' : Banach P)

abbrev Coeff := lp (fun _ : B.Index => ℂ) 1

def mass : ℝ := ∑' j, ‖B.gen j‖

private theorem norm_term_le (c : B.Coeff) (j) : ‖c j • B.gen j‖ ≤ ‖B.gen j‖ * ‖c‖ ^ (root P : ℝ)⁻¹ := by
  rw [norm_smul_class, mul_comm]; gcongr; exact lp.norm_apply_le_norm one_ne_zero c j

theorem summable_smul (c : B.Coeff) : Summable fun j => c j • B.gen j := (B.summable.mul_right _).of_norm_bounded (B.norm_term_le c)

private def totalₗ : B.Coeff →ₗ[ℂ] Class P where
  toFun c := ∑' j, c j • B.gen j
  map_add' c d := ((B.summable_smul c).tsum_add (B.summable_smul d)) ▸ tsum_congr fun j => add_smul (c j) (d j) _
  map_smul' a c := ((B.summable_smul c).tsum_const_smul a) ▸ tsum_congr fun j => mul_smul a (c j) _

def total : B.Coeff →L[ℂ] Class P :=
  ⟨B.totalₗ, continuous_of_root_bound B.totalₗ.toAddMonoidHom B.mass fun c => tsum_of_norm_bounded (B.summable.hasSum.mul_right _) (B.norm_term_le c)⟩

instance : IsClosed (B.total.ker : Set B.Coeff) := B.total.isClosed_ker

@[coe] def Space : Type := B.Coeff ⧸ B.total.ker

instance : CoeSort (Banach P) Type := ⟨Space⟩
instance : NormedAddCommGroup B := inferInstanceAs (NormedAddCommGroup (B.Coeff ⧸ B.total.ker))
instance : NormedSpace ℂ B := inferInstanceAs (NormedSpace ℂ (B.Coeff ⧸ B.total.ker))
instance : CompleteSpace B := inferInstanceAs (CompleteSpace (B.Coeff ⧸ B.total.ker))

private def proj : B.Coeff →L[ℂ] B := ⟨B.total.ker.mkQ, continuous_quot_mk⟩

private theorem norm_proj_le (c) : ‖B.proj c‖ ≤ ‖c‖ := Submodule.Quotient.norm_mk_le _ c

def incl : B →L[ℂ] Class P := ⟨B.total.ker.liftQ B.total le_rfl, continuous_quot_lift _ B.total.continuous⟩

theorem exists_vec (j : B.Index) : ∃ y : B, B.incl y = B.gen j ∧ ‖y‖ ≤ 1 := by
  classical
  refine ⟨B.proj (lp.single 1 j 1), ?_, (B.norm_proj_le _).trans (by simp [lp.norm_single])⟩
  exact (tsum_eq_single j fun i h => by simp [h]).trans (by simp)

def vec (j : B.Index) : B := (B.exists_vec j).choose

@[simp] theorem incl_vec (j) : B.incl (B.vec j) = B.gen j := (B.exists_vec j).choose_spec.1
attribute [irreducible] incl

def sum : Banach P := ⟨B.Index ⊕ B'.Index, Sum.elim B.gen B'.gen, Summable.sum _ B.summable B'.summable⟩

def mulLeft (x : Class P) : Banach P :=
  ⟨B.Index, fun j => x * B.gen j, (B.summable.mul_left ‖x‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_mul_le _ _⟩

end Banach

end Grand.Limit
