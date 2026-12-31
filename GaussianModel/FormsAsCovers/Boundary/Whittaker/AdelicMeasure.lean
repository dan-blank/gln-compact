import GaussianModel.FormsAsCovers.Boundary.Whittaker.AveragesDense
import GaussianModel.FormsAsCovers.Boundary.Whittaker.DualSubspace
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary
open Filter Topology Grand Grand.Limit Grand.Cusp Matrix GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Boundary.Whittaker
variable {P : Type} {n j j' : ℕ} [HasField n] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E] {t : AdelicVector n}
  {e : j + 1 = frank n} {Λ : Frame n (j + 1)} {K : Set (Frame n (j + 1))} {W V : GA (frank n) (Fld n) → ℝ} {W' V' : Frame n (j + 1) → ℝ}

def Support.generic (S : Support P n) : Support P n := { S with band := 0, band_nonneg _ := le_rfl }

namespace Whittaker

variable (e) in
def mat (Λ : Frame n (j + 1)) : Matrix (Fin (frank n)) (Fin (frank n)) (Adele (Fld n)) := .of fun i => Λ (i.cast e.symm)

variable [Divisors P]

end Whittaker

variable [Divisors P]

variable (S early late t) in
structure Horocycle : Prop where
  halves : Halves S early late
  spans : Spans S.generic late
  cell {φ} : IsBump φ t → ∃ a ∈ S.cells, ∃ Z, Small S.chain Z ∧ a ≤ early φ + Z

variable (S late e) in
structure Represents (W : GA (frank n) (Fld n) → ℝ) (W' : Frame n (j + 1) → ℝ) : Prop where
  weight : ∃ K, Fits S late 0 K ∧ IsWeight K W'
  eq (g) : ¬Near late S.Null 0 (rows e g) → W' (rows e g) = W g

theorem Represents.add (h : Represents S late e W W') (k : Represents S late e V V') (r : ℝ) : Represents S late e (W + r • V) (W' + r • V') := by
  obtain ⟨⟨K, f, w⟩, K', f', w'⟩ := And.intro h.1 k.1
  refine ⟨⟨K ∪ K', ⟨f.1.union f'.1, fun Λ m => m.elim (f.2 Λ) (f'.2 Λ), f.3, fun Λ m => m.elim (f.4 Λ) (f'.4 Λ)⟩,
    .of_zero (w.1.add (w'.1.const_smul r)) fun Λ m => ?_⟩, fun g m => by simp [h.eq g m, k.eq g m]⟩
  simp [w.eq_zero (not_or.1 m).1, w'.eq_zero (not_or.1 m).2]

variable (e) in
def Measures.group (M : Measures S late E) (W : GA (frank n) (Fld n) → ℝ) : E := M.ν 0 (Classical.epsilon (Represents S late e W))

end FormsAsCovers.Boundary
