import GaussianModel.FormsAsCovers.Boundary.LowerBound.FlatMajorant

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain MeasureTheory Filter Topology Finset
open scoped Matrix
variable {n : ℕ} {c : Chain n} {w ρ s ε : ℝ} {g q : GL (Fin n) ℝ} {x : Fin n → 𝔸} {i : Fin n}

def Close (w : ℝ) (g : GL (Fin n) ℝ) (i : Fin n) : Prop := ∀ j, |(g.1 - 1) j i| < w

theorem Close.mono {w'} (h : Close w g i) (l : w ≤ w') : Close w' g i := fun j => (h j).trans_le l

def probe (i : Fin n) (w : ℝ) : Test (Fin n) ℝ := diff i (splitProductTest n i wide (narrow w))

@[simp] theorem integral_testFunction : ∫ x, probe i w x = 0 := integral_sub_translate ..

end FormsAsCovers.Boundary.Lower
