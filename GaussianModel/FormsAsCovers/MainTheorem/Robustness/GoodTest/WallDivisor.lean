import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.InnerDivisors
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.Main
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Defs

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit
open GaussianFoundations Grand Grand.Limit Filter Topology Set
open FormsAsCovers.Cover.Model (Special)

namespace Diagonal.True.Footed
variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {P α : Type} [Divisors P] [Fintype α] {𝓖 : Grand.Setting L n} {X : Summit.Model P d}
  {turn : (α → Special n) → P → P} {R : Footed 𝓖 X turn} {u v : P → ℝ}

theorem IsInner.same (a : R.IsInner u) (e : u = v := by module) : R.IsInner v := e ▸ a

theorem Comes.exists_abs_le (a : R.Comes u) : ∃ M > 0, ∀ p, |u p| ≤ M * R.size p := by
  obtain ⟨w, c, rfl⟩ := a
  obtain ⟨M, l⟩ := Divisors.exists_le c
  refine ⟨|M| + 1, by positivity, fun p => ?_⟩
  obtain ⟨q, e⟩ | e := R.map.isPull.apply p <;> simp only [size, e]
  exacts [(l q).trans (mul_le_mul_of_nonneg_right ((le_abs_self M).trans (lt_add_one _).le) (majorant_pos q).le), by simp]

variable (R) in
structure Both (π : P → P) (u : P → ℝ) : Prop where
  comes : R.Comes u
  inner : R.IsInner u ∧ R.IsInner (u ∘ π)

variable {π : P → P}

theorem IsInner.both (a : R.IsInner u) (b : R.IsInner (u ∘ π)) : R.Both π u := ⟨a.1, a, b⟩

namespace Both

theorem same (a : R.Both π u) (e : u = v := by module) : R.Both π v := e ▸ a

theorem add (a : R.Both π u) (b : R.Both π v) : R.Both π (u + v) := (a.2.1.add b.2.1).both (a.2.2.add b.2.2)

theorem sup (a : R.Both π u) (b : R.Both π v) : R.Both π (u ⊔ v) := (a.2.1.sup b.2.1).both (a.2.2.sup b.2.2)

theorem smul (a : R.Both π u) {t : ℝ} (z : 0 ≤ t) : R.Both π (t • u) := (a.2.1.smul z).both (a.2.2.smul z)

end Both

variable [Fact (R.size ∘ π ≤ R.size)]
variable (size : R.Both π R.size)
include size

end Diagonal.True.Footed

end FormsAsCovers.Summit
