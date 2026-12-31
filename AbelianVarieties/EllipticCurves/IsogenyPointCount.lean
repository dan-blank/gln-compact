import AbelianVarieties.EllipticCurves.TateBadReductionPoints

namespace Map
open WeierstrassCurve Function Polynomial Filter
open scoped Classical

section AlgClosed
variable {F : Type*} [Field F] [IsAlgClosed F]

variable (W : WeierstrassCurve F)

lemma eventually_exists_xCoord_eq : ∀ᶠ x in cofinite, ∃ P : W.toAffine.Point, P ≠ 0 ∧ xc P = x := by
  have h0 : (X ^ 4 - C W.b₄ * X ^ 2 - C (2 * W.b₆) * X - C W.b₈ : F[X]) ≠ 0 :=
    Monic.ne_zero (by monicity!)
  filter_upwards [eventually_cofinite_not_isRoot h0] with x hx
  obtain ⟨y, hy⟩ := exists_equation W x
  refine ⟨.some x y ((W.toAffine.nonsingular_iff' x y).2 ⟨hy, ?_⟩), nofun, rfl⟩
  simp only [IsRoot.def, eval_sub, eval_pow, eval_mul, eval_X, eval_C, b₄, b₆, b₈,
    Affine.equation_iff] at hx hy
  grind

instance instInfinitePointToAffine : Infinite W.toAffine.Point :=
  have : Infinite F := inferInstance
  Set.infinite_univ_iff.1 <| .of_image xc <|
    (Set.infinite_of_finite_compl (eventually_exists_xCoord_eq W)).mono fun _ h =>
      h.imp fun _ h => ⟨trivial, h.2⟩

end AlgClosed

variable {K : Type*} [Field K] {W W' : WeierstrassCurve K}

variable {φ : Pt W (AlgebraicClosure K) →+ Pt W' (AlgebraicClosure K)} (hφ : IsIsogeny W W' φ)
include hφ

omit hφ in
lemma exists_ptEquiv {γ : VariableChange K} (h : γ • W = W') :
    ∃ e : Pt W' (AlgebraicClosure K) ≃+ Pt W (AlgebraicClosure K), ∀ P ≠ 0,
      xc (e P) = (γ.u ^ 2 : K) • xc P + algebraMap K _ γ.r ∧
        yc (e P) = (γ.u ^ 3 : K) • yc P + (γ.u ^ 2 * γ.s : K) • xc P + algebraMap K _ γ.t := by
  have := exists_pointEquiv (W.map (algebraMap K (AlgebraicClosure K))) (γ.map (algebraMap K _))
  rw [map_variableChange, h] at this
  simpa [Algebra.smul_def] using! this

end Map
