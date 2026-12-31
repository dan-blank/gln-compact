import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.CasimirHomotopy

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix Asymptotics
open Capelli hiding Mat word Q
open Datum (Bd)

variable {n k : ℕ} {H : ℝ}

section

variable {A : Type*} [Ring A] [Algebra ℂ A] {L : Matrix (Fin n) (Fin n) A} {u v : Mat n}

def form (L : Fin n → Fin n → A) (u w : Fin n → ℂ) : A := ∑ a, ∑ b, (u a * w b) • L a b

end

theorem rightD_comm {B : FormOperator n} (h : B ∈ special n) (e a b) : Commute (rightD e a b) B := by
  convert ((weyl e).commute_right (fun k l ne => (mem_special.1 h e k l ne).symm) b a).symm using 1
  simp [rightD, traceless, less, eq_comm]

theorem isGL_rightD (e) : HasGLCommutators (rightD (n := n) e) := HasGLCommutators.less (fun a b c d => ((weyl e).R_R b a d c).trans rfl) fun a b =>
  .smul_left (by simp [← commutator_eq_zero_iff_commute, sum_bracket, Weyl.R_R]) _

variable (a : Datum k H)

def cols : Mat (k + 2) := of (Fin.cons a.x.2.1 (a.b ·.succ))

def rows : Mat (k + 2) := of (Fin.cons (tau a.x) fun j => star (a.b j.succ))

def scale : Fin (k + 2) → ℂ := Fin.cons a.l (Fin.cons (a.l : ℂ)⁻¹ 1)

def lat : Mat (k + 2) := of fun j => (scale a j)⁻¹ • rows a j ᵥ* gm a.x

def lat' : Mat (k + 2) := (of fun j => scale a j • (gm a.x)⁻¹ *ᵥ cols a j)ᵀ

theorem scale_ne (j) : scale a j ≠ 0 := j.cases (lam_ne a) (·.cases (inv_ne_zero (lam_ne a)) fun _ => one_ne_zero)

theorem rows_cols (i j) : rows a i ⬝ᵥ cols a j = if i = j then 1 else 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases
  exacts [tau_p a.nat.mem, a.adapted.tau (Fin.succ_ne_zero _), a.adapted.p (Fin.succ_ne_zero _), a.adapted.orth ..]

theorem lat_mul : lat a * lat' a = 1 := Matrix.ext fun i j => by
  change (scale a i)⁻¹ • rows a i ᵥ* gm a.x ⬝ᵥ scale a j • (gm a.x)⁻¹ *ᵥ cols a j = _
  rw [smul_dotProduct, dotProduct_smul, dotProduct_mulVec, vecMul_vecMul, gm_inv a.nat.mem, vecMul_one, rows_cols]
  obtain rfl | h := eq_or_ne i j <;> simp [*, scale_ne]

theorem gm_eq : (cols a)ᵀ * pair a.l (a.l : ℂ)⁻¹ * lat a = gm a.x := by
  have : pair a.l (a.l : ℂ)⁻¹ * lat a = rows a * gm a.x := Matrix.ext fun i j => (diagonal_mul ..).trans (mul_inv_cancel_left₀ (scale_ne a i) _)
  rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, mul_eq_one_comm.1 (Matrix.ext (rows_cols a) : rows a * (cols a)ᵀ = 1), Matrix.one_mul]

theorem bd_cols (j) : Bd fun a : Datum k H => cols a j := j.cases (Datum.bd sym_p) fun _ => Datum.bd (Datum.sym_b _)

theorem bd_rows (j) : Bd fun a : Datum k H => rows a j := j.cases (Datum.bd sym_t) fun _ => Datum.bd (Datum.sym_b _).star

theorem bd_lat (j) : Bd fun a : Datum k H => lat a j := by
  refine j.cases ?_ (·.cases ?_ fun j => ?_)
  · convert Datum.bd (k := k) (H := H) (sym_t.vecMul sym_g) using 2 with a; exact (vecMul_smul (tau a.x) (a.l : ℂ)⁻¹ (gm a.x)).symm
  · convert Datum.bd_tiny (k := k) (H := H) using 2 with a; exact congrArg (· • star (a.b 1) ᵥ* gm a.x) (inv_inv (a.l : ℂ))
  · convert Datum.bd_flat (H := H) (Datum.sym_b j.succ.succ).star fun a => a.adapted.p (Fin.succ_ne_zero _) using 2; exact (congrArg (· • _) inv_one).trans (one_smul ℂ _)

theorem bd_det {M : Datum k H → Mat (k + 2)} (h : ∀ j, Bd (M · j)) : (fun a => (M a).det) =O[⊤] fun _ => (1 : ℝ) := by
  simp only [det_apply']
  exact .fun_sum fun s _ => .const_mul_left ((IsBigO.finsetProd fun i _ => h (s i) i).congr_right (by simp)) _

theorem det_lat' : (fun a : Datum k H => (lat' a).det) =O[⊤] fun _ => (1 : ℝ) := by
  have : (fun a : Datum k H => (gm a.x).det⁻¹) =O[⊤] fun _ => (1 : ℝ) := isBigO_top.2 ⟨H, fun a => by
    rw [norm_one, mul_one, norm_inv]; exact a.nat.size.trans' (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (norm_nonneg _))⟩
  refine (this.mul (bd_det bd_cols)).congr (fun a => ?_) (by simp)
  rw [inv_mul_eq_iff_eq_mul₀ (show (gm a.x).det ≠ 0 from a.nat.mem.2), ← det_mul, ← gm_eq, Matrix.mul_assoc, lat_mul]
  simp [pair, show (a.l : ℂ) ≠ 0 from lam_ne a]

theorem bd_lat' (j) : Bd fun a : Datum k H => lat' a j := fun i => by
  refine (det_lat'.mul (bd_det (M := fun a => (lat a).updateRow i (Pi.single j 1)) fun b c => ?_)).congr (fun a => ?_) (by simp)
  · by_cases h : b = i
    · simpa only [h, updateRow_self] using isBigO_const_const _ one_ne_zero _
    · simpa only [updateRow_ne h] using bd_lat b c
  rw [← adjugate_apply, ← smul_eq_mul, ← Matrix.smul_apply]; simp only [← inv_eq_right_inv (lat_mul a), det_nonsing_inv]; rfl

def lft : Matrix (Fin (k + 2)) (Fin (k + 2)) (FormOperator (k + 2)) := between (cols a) (rows a)ᵀ (leftFormDerivation false)

def rgt : Matrix (Fin (k + 2)) (Fin (k + 2)) (FormOperator (k + 2)) := between (lat a) (lat' a) (rightD false)

end FormsAsCovers.Summit.Tempered.Leaf
