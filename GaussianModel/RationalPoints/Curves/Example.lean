import GaussianModel.RationalPoints.Statement.Examples
import GaussianModel.RationalPoints.Scalars.SeparablyClosed
import GaussianModel.Foundations.Integers.Main

namespace GaussianFoundations.Points
open Integers Lin.Sub

theorem isExample {L : Lin} [World L] [Integers.Large L] (Θ : Integers.Theta L) (h : ∀ (n : ℕ) (x : L.M), n ≠ 0 → n • x = 0 → x = 0) : IsExample L := by
  obtain ⟨x, ne⟩ : ∃ x : L.M, x ≠ 0 := by
    by_contra! e
    simpa using congrArg rk (show (⊤ : L.Sub Unit) = ⊥ from bot_unique fun _ _ => funext fun _ => e _)
  obtain ⟨k, _, g, _, s, -⟩ := exists_ground L ⟨x, mt (h 2 x two_ne_zero) ne⟩
  exact ⟨inferInstance, inferInstance, ‹_›, k, _, g,
    charZero_of_inj_zero fun n e => by_contra fun p => ne (h n x p (by rw [← Nat.cast_smul_eq_nsmul k, e, zero_smul])), _, s, Θ, _, Θ.cover, Flow.line.lie, rfl⟩

end GaussianFoundations.Points
