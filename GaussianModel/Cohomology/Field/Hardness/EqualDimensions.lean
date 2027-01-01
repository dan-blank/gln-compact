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

variable [Nonempty α] {y : GaussianFoundations.Flag ((lin R).Sub α)} {p : ℝ → Matrix α α R} {π : α → Perm σ}

variable {ν : ℝ → R} {H : Perm σ → R}

end GaussianCohomology.Fields
