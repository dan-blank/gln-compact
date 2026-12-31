import GaussianModel.AllRanks.Column.Approximation
import GaussianModel.FormsAsCovers.ShtukaSquare.Equation.RemoteChains
import GaussianModel.FormsAsCovers.ShtukaSquare.GenericFibre.Homogeneity
import GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Orders
import GaussianModel.FormsAsCovers.ShtukaSquare.Different.Cells
import GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Square
import GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.LineHeights.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.Shtukas

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True Equation Diagonal
open scoped Pointwise

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {a : ℕ}

structure Choice where
  {𝔾 : Subgroup (GL (Fin n) 𝔸)}
  {𝓖 : Setting L n}
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A : Set (Op (Sht (matrices L) n))}
  M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A
  Q : HodgeSquare M
  {γ : ℕ → V}
  mem (i : ℕ) : (γ i).1 ∈ thetas n

variable {L n}

abbrev Choice.square (c : Choice L n) : Square L n := c.Q.square c.mem

open Different

omit [NeZero (2 * frank n - 2)] in
theorem label_special {q : ℕ} [Fact q.Prime] (ι : Fld n →+* ℚ_[q]) (g) : (label ι g).1 ∈ special n := by
  let φ := (resEquiv n).symm.toMonoidHom.comp ((Hodge.embed ι).codRestrict _ (Hodge.embed_mem ι))
  let χ := Matrix.GeneralLinearGroup.det.comp φ
  refine ⟨φ g.toGL, Column.mem_of_transvection (H := (χ.comp Matrix.SpecialLinearGroup.toGL).ker) (fun {i j} ne c => ?_) g, restrictScalarsGL_symm ..⟩
  let d := Matrix.GeneralLinearGroup.mkOfDetNeZero (.diagonal fun k => if k = i then (2 : ℚ_[q]) else 1) (by simp)
  let t := (Matrix.SpecialLinearGroup.transvection ne c).toGL
  have : t * t * d = d * t := Units.ext <| show Matrix.transvection i j c * .transvection i j c * .diagonal _ = .diagonal _ * .transvection i j c by
    rw [Matrix.transvection_mul_transvection_same _ _ ne]; ext x y
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]; grind
  have e := congrArg χ this
  rw [map_mul, map_mul, map_mul, mul_assoc, mul_comm (χ d)] at e
  exact mul_eq_right.1 e

end FormsAsCovers.Blur
