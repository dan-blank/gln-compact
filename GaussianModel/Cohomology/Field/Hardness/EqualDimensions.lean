import GaussianModel.Cohomology.Field.Hardness.Flags
noncomputable section
namespace GaussianCohomology.Fields
open Filter MeasureTheory GaussianFoundations GaussianFoundations.Laurent RamanujanBound Matrix Equiv
open scoped BigOperators
variable {N N' R σ α κ : Type} [Ring N] [Ring N'] [OpField R] [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

def ask (H : Perm σ → N) (B : Matrix (σ → Bool) (σ → Bool) ℤ →+* N) : N := ∑ π, ∑ b, H π * B (.single (b ∘ π) b 1)

def inner (Q : Nˣ) : N →+* N := MulSemiringAction.toRingHom _ N (ConjAct.toConjAct Q)

theorem inner_apply (Q : Nˣ) (x) : inner Q x = Q * x * ↑Q⁻¹ := rfl
theorem inner_map (φ : N →+* N') (Q x) : inner (Units.map φ.toMonoidHom Q) (φ x) = φ (inner Q x) := by simp [inner_apply]

theorem exists_question (π : α → Perm σ) : ∃ Q : (Matrix (σ → Bool) (σ → Bool) (Matrix α α R))ˣ,
    ↑Q = ask (fun ρ => scalar _ (fibre R π ρ)) (Int.castRingHom _).mapMatrix ∧
    ∀ A, compRingEquiv _ α R (inner Q A) = (compRingEquiv _ α R A).submatrix (question π).symm (question π).symm := by
  let E : (Matrix ((σ → Bool) × α) ((σ → Bool) × α) R)ˣ := ⟨(question π).symm.toPEquiv.toMatrix, (question π).toPEquiv.toMatrix,
    by simp [← PEquiv.toMatrix_trans, ← toPEquiv_trans], by simp [← PEquiv.toMatrix_trans, ← toPEquiv_trans]⟩
  refine ⟨E.map (compRingEquiv _ α R).symm.toMonoidHom, ?_, fun A => ?_⟩
  · ext b c a a'
    simp only [ask, Matrix.sum_apply, scalar_apply, diagonal_mul, fibre, RingHom.mapMatrix_apply, map_single, map_one]
    simp [E, single_apply, ite_and, apply_ite fun A : Matrix α α R => A a a', Matrix.one_apply, ← eq_comp_symm]
    rw [Finset.sum_eq_single (π a) (fun _ _ n => by simp only [n.symm, ite_false, ite_self]) (by simp)]; simp
  · simp only [inner_apply, map_mul]
    change E.1 * compRingEquiv _ α R A * E.2 = _
    simp only [E, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl

variable [Norm N] [Norm N']

structure Steady (ν : ℝ → N) (H : Perm σ → N) (δ : ℝ) : Prop extends IsFlag ν where
  parts : CompleteOrthogonalIdempotents H
  norm_le : gap ν (levels H 0) ≤ 1
  question : ∃ (B : _) (Q : Nˣ), (∀ m t π, Commute (DFunLike.coe (F := _ →+* N) B m) (ν t) ∧ Commute (B m) (H π)) ∧
    ↑Q = ask H B ∧ gap ν (fun t => inner Q (ν t)) ≤ δ

variable [Neumann N] [Neumann N'] {δ : ℝ}

theorem Steady.map {ν : ℝ → N} {H : Perm σ → N} (h : Steady ν H δ) (φ : N →+* N') : Steady (fun t => φ (ν t)) (fun π => φ (H π)) δ := by
  obtain ⟨B, Q, c, e, l⟩ := h.question
  refine ⟨h.toIsFlag.map φ, h.parts.map φ, ?_, φ.comp B, Q.map φ.toMonoidHom, fun m t π => ⟨(c m t π).1.map φ, (c m t π).2.map φ⟩,
    by simp [e, ask], by simpa only [inner_map, gap_map]⟩
  convert (gap_map φ ..).trans_le h.norm_le; simp [levels]

def moved (y : GaussianFoundations.Flag ((lin R).Sub α)) (π : α → Perm σ) : ℝ := normalisedDist (rep (σ → Bool) y) (move (question π) (rep (σ → Bool) y))

variable [Nonempty α] {y : GaussianFoundations.Flag ((lin R).Sub α)} {p : ℝ → Matrix α α R} {π : α → Perm σ}

variable (π) in
theorem Presents.question (h : Presents y p) : ∃ Q : (Matrix (σ → Bool) (σ → Bool) (Matrix α α R))ˣ,
    ↑Q = ask (fun ρ => scalar _ (fibre R π ρ)) (Int.castRingHom _).mapMatrix ∧
    gap (fun t => scalar _ (p t)) (fun t => inner Q (scalar _ (p t))) = moved y π ^ 2 :=
  (exists_question π).imp fun Q ⟨e, c⟩ => ⟨e, (gap_map (compRingEquiv _ α R).toRingHom ..).symm.trans <| by
    simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, c, moved] using (h.rep.excess (h.rep.move (RamanujanBound.question π))).2⟩

variable {ν : ℝ → R} {H : Perm σ → R}

end GaussianCohomology.Fields
