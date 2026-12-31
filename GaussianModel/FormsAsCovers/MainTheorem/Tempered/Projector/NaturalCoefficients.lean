import GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.SmoothedCoefficients

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix Asymptotics

attribute [-simp] Complex.coe_smul

variable {n k : ℕ} {κ : Type} {H : ℝ} {d : ℤ}

def perp (j : Option (Fin n)) (p : Fin n → ℂ) : Fin n → ℂ := j.elim p fun i => Pi.single i 1 - tauCovector p i • p

def basic (q : Bool × Option (Fin n)) (p : Fin n → ℂ) (x : Point n) : Flat n := cond q.1 (Sum.elim (0 : Fin n → ℂ) (wV q.2 p ᵥ* gm x)) (Sum.elim (perp q.2 p) 0)

def cost (q : Bool × Option (Fin n)) : ℤ := cond q.1 (1 - wt q.2) (1 + wt q.2)

def contr (p : Fin n → ℂ) (x : Point n) : List (Bool × Bool × Option (Fin n)) → ExteriorFockSpace (Idx n) →ₗ[ℂ] ℂ
  | [] => .proj ∅
  | q :: L => contr p x L ∘ₗ clL false q.1 (basic q.2 p x)

def Graded (σ : κ × Datum k H → ℝ) (w : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))) : Prop :=
  ∀ L, (fun a => contr a.2.x.2.1 a.2.x L (w a)) =O[⊤] fun a => a.2.R ^ (L.map (cost ·.2)).sum * σ a

variable {σ ρ : κ × Datum k H → ℝ} {w w' : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))}

theorem Graded.add (h : Graded σ w) (j : Graded σ w') : Graded σ fun a => w a + w' a := fun L => ((h L).add (j L)).congr_left (by simp)

def Moves (ρ : κ × Datum k H → ℝ) (v : κ × Datum k H → Flat (k + 2)) : Prop :=
  ∀ e σ w, Graded σ w → Graded (fun a => ρ a * σ a) fun a => clL false e (v a) (w a)

lemma Moves.add {v v'} (p : Moves ρ v) (q : Moves ρ v') : Moves ρ fun a => v a + v' a := fun e σ w h => by
  simp only [clL_apply, clAt_add]; exact (p e σ w h).add (q e σ w h)

lemma Moves.sum {J} (s : Finset J) {v : J → _} (p : ∀ j, Moves ρ (v j)) : Moves ρ fun a => ∑ j ∈ s, v j a := by
  classical induction s using Finset.induction with
  | empty => exact fun _ _ _ _ L => (isBigO_zero ..).congr_left (by simp [clL_apply, clAt])
  | insert a s m h => simpa [m] using (p a).add h

def HasWordCoefficientBounds (σ : κ × Datum k H → ℝ) (w : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))) : Prop :=
  ∀ L, (fun a => word a.2.l a.2.x L (w a)) =O[⊤] fun a => (∏ q : Bool × _, a.2.ratio q.2) * (a.2.R ^ L.length * σ a)

namespace HasWordCoefficientBounds

theorem zero : HasWordCoefficientBounds σ fun _ => 0 := fun _ => (isBigO_zero ..).congr_left (by simp)

variable (h : HasWordCoefficientBounds σ w)
include h

theorem add (j : HasWordCoefficientBounds σ w') : HasWordCoefficientBounds σ fun a => w a + w' a := fun L => ((h L).add (j L)).congr_left (by simp)

theorem sub (j : HasWordCoefficientBounds σ w') : HasWordCoefficientBounds σ fun a => w a - w' a := fun L => ((h L).sub (j L)).congr_left (by simp)

theorem congr (e : ∀ a, w a = w' a) : HasWordCoefficientBounds σ w' := funext e ▸ h

theorem mono (l : σ =O[⊤] ρ) : HasWordCoefficientBounds ρ w := fun L => (h L).trans ((isBigO_refl ..).mul ((isBigO_refl ..).mul l))

theorem smul {f : κ × Datum k H → ℂ} {g : _ → ℝ} (b : f =O[⊤] g) (e : ∀ a, g a * σ a = ρ a) : HasWordCoefficientBounds ρ fun a => f a • w a :=
  fun L => (b.mul (h L)).congr (by simp) fun a => by rw [← e]; ring

end HasWordCoefficientBounds

end FormsAsCovers.Summit.Tempered.Leaf
