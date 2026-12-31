import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.GradedModule
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.Main

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Flat

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {Q R : ℕ → Set Site} {h J : ℕ} {φ : ℕ → Profile G} {κ : ℕ → ℝ} {Y Y' L L' : ℕ → Sys Ω}
  {X : Graded v.variety h} {Z : Sheaf v.variety} (t : IsThin S φ)

include t

variable (u : Undoes 𝓕 φ L L') (y : 𝓕.Mild Y)
include u y

variable [IsAddTorsionFree Ω.M] (e : 𝓕.𝒰 = hyperfilter ℕ)
include e

omit t e in
theorem Undoes.induction {C : (ℕ → Sys Ω) → Prop} (s : C Y) (pad : ∀ Y, 𝓕.Mild Y → C Y → C (Y * (L * L')))
    (step : ∀ Y L L', Undoes 𝓕 φ L L' → 𝓕.Mild Y → C Y → C (Y * L * (L * L') ^ depth)) {a b k} (l : depth * (a + b) ≤ k) :
    C (Y * (L ^ a * L' ^ b * (L * L') ^ k)) := by
  let M : Submonoid (ℕ → Sys Ω) := ⟨⟨{X | 𝓕.Mild X ∧ ∀ Y, 𝓕.Mild Y → C Y → C (Y * X)},
    fun a b => ⟨a.1.mul b.1, fun Y y c => mul_assoc Y _ _ ▸ b.2 _ (y.mul a.1) (a.2 Y y c)⟩⟩, .one, by simp⟩
  have m {L L'} (u : Undoes 𝓕 φ L L') : L * (L * L') ^ depth ∈ M := ⟨u.left.mul ((u.left.mul u.right).pow _), fun Y => mul_assoc Y _ _ ▸ step Y L L' u⟩
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  convert (mul_mem (mul_mem (pow_mem (m u) a) (pow_mem (m u.symm) b)) (M.pow_mem ⟨u.left.mul u.right, pad⟩ k)).2 Y y s using 2
  rw [mul_comm L' L, mul_pow L (_ ^ _), mul_pow L' (_ ^ _), mul_mul_mul_comm (L ^ a) _ (L' ^ b), pow_add, pow_mul, pow_add, ← mul_assoc]

variable {a b k : ℕ} (l : depth * (a + b) ≤ k)
include l

end

end SteinbergRankThree.Picard.Modules
