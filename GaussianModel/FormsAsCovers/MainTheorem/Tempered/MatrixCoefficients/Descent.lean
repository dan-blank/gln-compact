import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.NoDiscreteSeries

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity Filter Topology Set Real
open Newton (invertibles wirtingerDeriv tw)
open Capelli (Mat Weights leftFunDerivation traceless less_apply capAt)
open Complex (I)
open Matrix (of)

variable {n N : ℕ} {κ : Type} {r r' : ℝ} {F : κ → Weights 2} {f : Weights 2} {c : Bool → ℂ} {ε : ℂ}

def scalar (z : ℂˣ) : Module.End ℂ (Weights n) := Capelli.translate (.scalar _ z) 1

theorem scalar_apply (z) (f : Weights n) (g) : scalar z f g = f (z.1 • g) := (translate_apply ..).trans (congrArg f (by ext; simp))

theorem scalar_envelope (z) {D} (m : D ∈ Capelli.envelope n) : Commute (scalar z) D := by
  suffices scalar z = Capelli.translate (n := n) 1 (.scalar _ z) by rw [this]; exact Capelli.envelope_translate m _
  exact LinearMap.ext fun f => Weights.ext fun g _ => by rw [scalar_apply, translate_apply]; congr 1; ext; simp [mul_comm]

theorem block_two {A : Type*} [Ring A] [Algebra ℂ A] (L : Matrix (Fin 2) (Fin 2) A) : block (k := 0) L 0 = capAt L 0 := by
  rw [capAt, Capelli.cap, Capelli.minor, show Finset.univ = {1, Equiv.swap (0 : Fin 2) 1} by decide, Finset.sum_pair (by decide)]
  simp [block, Capelli.word, less_apply, sub_eq_add_neg]

def IsType (c : Bool → ℂ) (ε : ℂ) (f : Weights 2) : Prop := IsEigen c f ∧ scalar (-1) f = ε • f

namespace IsType
variable (h : IsType c ε f)
include h

theorem map {D} (a : ∀ e, Commute (capAt (leftFunDerivation e) 0) D) (b : Commute (scalar (-1)) D) : IsType c ε (D f) :=
  have key {B} {z : ℂ} (c : Commute B D) (e : B f = z • f) : B (D f) = z • D f := (LinearMap.congr_fun c.eq f).trans ((congrArg D e).trans (map_smul ..))
  ⟨fun e => key (by rw [block_two, capAt_rightF]; exact a e) (h.1 e), key b h.2⟩

theorem left {D} (m : D ∈ Capelli.envelope 2) : IsType c ε (D f) :=
  h.map (fun e => capAt_rightF (n := 2) e 0 ▸ (commute_rightAlg (commute_rightF m) (Capelli.capAt_mem _ (rightF_mem e) 0)).symm) (scalar_envelope _ m)

theorem right (e a b) : IsType c ε (rightF e a b f) := h.map (fun _ => commute_rightF (Capelli.capAt_envelope _ _) ..) (translate_rightF ..)

end IsType

def torus (s : ℂ) : Mat 2 := ![![(s / 2).exp, 0], ![0, (-(s / 2)).exp]]

theorem det_torus (s) : (of (torus s)).det = 1 := by simp [torus, Complex.exp_neg]

def lower (e : Bool) (α : ℂ) (F : κ → Weights 2) (i : κ) : Weights 2 := leftFunDerivation e 0 0 (F i) - α • F i

variable (r c ε N F) in
structure Good : Prop where
  decays : Decays r N F
  type (i) : IsType c ε (F i)

end FormsAsCovers.Summit.Tempered.Coef
