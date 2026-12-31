import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n] {w : ℂ_[p]} {ν : Fam p X.E}
theorem exists_projection_matrix_onto_submodule (I : Submodule ℚ_[p] (n → ℚ_[p])) : ∃ R : Matrix n n ℚ_[p], (∀ x, R *ᵥ x ∈ I) ∧ ∀ x ∈ I, R *ᵥ x = x := by
  obtain ⟨g, h⟩ := I.subtype.exists_leftInverse_of_injective I.ker_subtype
  refine ⟨LinearMap.toMatrix' (I.subtype ∘ₗ g), fun x => ?_, fun x m => ?_⟩ <;> rw [← toLin'_apply, toLin'_toMatrix']
  exacts [(g x).2, congrArg Subtype.val (LinearMap.congr_fun h ⟨x, m⟩)]
theorem matrix_ext_of_mulVec_eq {A B : Matrix n n ℚ_[p]} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := toLin'.injective (LinearMap.ext h)
theorem tendsto_smul_conj_sub_commutator {A : Type} [NormedField A] {s : ℕ → A} {a b : ℕ → Matrix n n A} {L : Matrix n n A} (h : Tendsto (fun k => s k • (a k - 1)) atTop (nhds L))
    (t : Tendsto b atTop (nhds 1)) (e : ∀ k, a k * b k = 1) (Y) : Tendsto (fun k => s k • (a k * Y * b k - Y)) atTop (nhds (L * Y - Y * L)) := by
  simpa [sub_mul, mul_sub, smul_sub, mul_assoc, e] using ((h.mul_const Y).sub (h.const_mul Y)).mul t
def kbW (l : X.E → Matrix n n ℚ_[p]) : FreeMagma X.E → Matrix n n ℚ_[p]
  | .of e => l e
  | .mul u v => kbW l v * kbW l u - kbW l u * kbW l v
end ProPGrothendieck.SurfaceGroupOuterActions.B
