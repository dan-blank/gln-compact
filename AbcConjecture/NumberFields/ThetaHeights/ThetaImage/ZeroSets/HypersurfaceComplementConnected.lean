module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ZeroSets.Statement
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ZeroSets.LinewisePolynomial

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

private theorem joinedIn_compl_zeroSet {d : ℕ} (D : MvPolynomial (Fin d) ℂ) {x y : Fin d → ℂ}
    (hx : eval x D ≠ 0) (hy : eval y D ≠ 0) :
    JoinedIn {s : Fin d → ℂ | eval s D ≠ 0} x y := by
  have hp : restrictLine D x (y - x) ≠ 0 := by
    intro h
    apply hx
    have := eval_restrictLine D x (y - x) 0
    rw [h] at this
    simpa using this.symm
  have hcount : {z : ℂ | (restrictLine D x (y - x)).IsRoot z}.Countable :=
    (Polynomial.finite_setOfPred_isRoot hp).countable
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hconn := hcount.isPathConnected_compl_of_one_lt_rank hrank
  have h0 : (0 : ℂ) ∈ {z : ℂ | (restrictLine D x (y - x)).IsRoot z}ᶜ := by
    simp [Polynomial.IsRoot, eval_restrictLine, hx]
  have h1 : (1 : ℂ) ∈ {z : ℂ | (restrictLine D x (y - x)).IsRoot z}ᶜ := by
    simp [Polynomial.IsRoot, eval_restrictLine, hy]
  have hj := (hconn.joinedIn 0 h0 1 h1).map
    (f := fun z : ℂ => x + z • (y - x)) (by fun_prop)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hj
  refine hj.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  simpa [Polynomial.IsRoot, eval_restrictLine] using hz

public theorem hypersurfaceComplementConnected_holds : HypersurfaceComplementConnected := by
  intro d D hD
  have hne : {s : Fin d → ℂ | eval s D ≠ 0}.Nonempty := by
    by_contra h
    apply hD
    apply MvPolynomial.funext
    intro s
    by_contra hs
    exact h ⟨s, by simpa using hs⟩
  refine (isPathConnected_iff.2 ⟨hne, fun x hx y hy => ?_⟩).isConnected
  exact joinedIn_compl_zeroSet D hx hy

end AbcNumberFields.ThetaHeights
