import GaussianModel.QuaternionForms.Walls.Main

noncomputable section
namespace QuaternionForms.Threefold
open GaussianFoundations.Laurent Walls Walls.Elem Variety Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {B R ι : Type} [NRing B] [NRing R] [Fintype ι] {Z Z' : Variety B R ι} {i j : ι} {y : Pt B} {n : ι → ℝ≥0} {m m' : ℝ≥0}
  {ψ : ι → Pt R → ℝ≥0∞} {f g : Pt R → ℝ≥0∞}

structure Exchange (Z Z' : Variety B R ι) (i : ι) : Prop where
  alg : Z'.alg = Z.alg
  act : Z'.act = Z.act
  param {j : ι} : j ≠ i → Z'.Param j = Z.Param j
  le : ∃ C : ℝ≥0, ∀ x, Z'.depth i x ≤ C * Z.depth i x
  ge : ∃ C : ℝ≥0, ∀ x, Z.depth i x ≤ C * Z'.depth i x

namespace Exchange
variable (X : Exchange Z Z' i)
include X

theorem symm : Exchange Z' Z i := ⟨X.alg.symm, X.act.symm, fun o => (X.param o).symm, X.ge, X.le⟩
theorem depth_eq (o : j ≠ i) : Z'.depth j = Z.depth j := funext fun x => depth_eq_of_len fun _ _ p => Param.len_eq (X.param o ▸ p) x

theorem exists_le (j) : ∃ C : ℝ≥0, ∀ x, Z'.depth j x ≤ C * Z.depth j x := by
  obtain rfl | o := eq_or_ne j i
  exacts [X.le, ⟨1, by simp [X.depth_eq o]⟩]

theorem subset : Z.space y ⊆ Z'.space y := fun x h => ⟨X.alg ▸ h.1, fun j =>
  let ⟨_, l⟩ := X.symm.exists_le j; (ENNReal.mul_pos_iff.1 ((h.2 j).trans_le (l x))).2⟩

theorem space_eq : Z'.space y = Z.space y := X.symm.subset.antisymm X.subset

theorem coord (h : Z'.Coord y f) : Z.Coord y f := by
  induction h with
  | divisor d => exact .divisor ⟨by simpa only [Variety.Divides, X.act] using d.1, X.space_eq ▸ d.2⟩
  | add _ _ a b => exact a.add b
  | const_mul _ c a => exact a.const_mul c
  | congr _ e a => exact a.congr (e.mono X.subset)

theorem proper (o : j ≠ i) : Z'.Proper y j m f ↔ Z.Proper y j m f := by simp only [Variety.Proper, X.space_eq, X.depth_eq o]

variable (y) in
def map : Z.space y ≃ₜ Z'.space y := .setCongr X.space_eq.symm

theorem pulls : Pulls (X.map y) (Z.coords y) (Z'.coords y) := ⟨(X.map y).continuous, by rintro _ ⟨_, h, rfl⟩; exact (X.coord h).mem⟩

variable [y.IsAnchored]

end Exchange
end QuaternionForms.Threefold
