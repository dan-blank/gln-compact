import GaussianModel.Foundations.Theta.WeilInequality
import GaussianModel.Foundations.Theta.Rational
import GaussianModel.Foundations.Theta.MarkedLine.Main
import GaussianModel.Foundations.Theta.Bubble.Main
import GaussianModel.Foundations.Theta.Marks.Main
import GaussianModel.Foundations.Sheaves.Main
import GaussianModel.Foundations.Sheaves.Reduction.Main
import GaussianModel.Foundations.Hecke.Equidistribution

noncomputable section
namespace GaussianFoundations.Theta
open Filter
open Ideles hiding Class
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {C : ℝ} {P : Type} {N : ℕ} [HasLimits]

theorem exists_code (𝓜 : LargeMatrices K L) (H : Marks.HasCharges L C) (n : N ≠ 0) (e : P ≃ DegOne K) :
    ∃ (c : ℕ → ℝ) (L' : Lin) (_ : World L') (Λ : ModelUltralimit (.of atTop) (fun _ => L) c L') (Z : Flow) (q : Onto K Z) (A : Code L' (primes q e)),
      Z.Lie ∧ A.Lipschitz ∧ A.Faithful ∧ (∀ n p, Λ.term n (A.div p) = c n • 𝓜.div (some (e p).1)) ∧ ∀ u, q.map u = 1 → u ∈ U K N := by
  obtain ⟨_, B⟩ := exists_bubbles 𝓜
  have := Marks.marksSeparate 𝓜 B H
  obtain ⟨c, h, p⟩ := ((exists_faithful B n e).and (eventually_ge_atTop 1)).exists
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out _ (fun _ => L) c (Ultrafilter.of_le atTop) fun n => one_pos.trans_le (p n)
  exact ⟨c, L', _, Λ, h Λ⟩

theorem exists_code_rat (𝓜 : LargeMatrices ℚ L) (H : Marks.HasCharges L C) :
    ∃ (c : ℕ → ℝ) (L' : Lin) (_ : World L') (_ : ModelUltralimit (.of atTop) (fun _ => L) c L') (Z : Flow) (q : Onto ℚ Z)
      (A : Code L' (primes q ratPrimes)), Finite Z.ker ∧ A.Lipschitz ∧ A.Faithful :=
  have ⟨c, L', _, Λ, Z, q, A, lie, lip, f, _⟩ := exists_code 𝓜 H one_ne_zero ratPrimes
  ⟨c, L', _, Λ, Z, q, A, finite_ker q lie, lip, f⟩

variable (K) [ChargedBitModelsExist]

theorem exists_code_of_level (n : N ≠ 0) : ∃ (L : Lin) (_ : World L) (Z : Flow) (q : Onto K Z) (A : Code L (primes q (.refl _))),
    Z.Lie ∧ A.Lipschitz ∧ A.Faithful ∧ ∀ u, q.map u = 1 → u ∈ U K N := by
  obtain ⟨L, _, 𝓜, C, H⟩ := ChargedBitModelsExist.out K
  obtain ⟨c, L', _, Λ, Z, q, A, lie, lip, f, -, ker⟩ := exists_code 𝓜 H n (.refl _)
  exact ⟨L', _, Z, q, A, lie, lip, f, ker⟩

theorem weilBound [CodesGiveWeil] : WeilBound K := weilBound_of_flows fun N n => by
  obtain ⟨L, _, Z, q, A, lie, lip, f, ker⟩ := exists_code_of_level K n
  have := q.isMulCommutative
  exact ⟨Z, q, CodesGiveWeil.out A lie (independent_primes q _ ker) lip f, ker⟩

end GaussianFoundations.Theta
