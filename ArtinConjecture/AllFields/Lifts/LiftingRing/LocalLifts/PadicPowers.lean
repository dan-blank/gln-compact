import ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
open Topology
variable {p : ℕ} [Fact p.Prime] {M D T ι : Type} [Monoid M] [TopologicalSpace M] [Group D] [TopologicalSpace D] [TopologicalSpace T]

variable (p M) in
class ZPow : Prop where
  ex : ∀ g : M, ∃ f : ℤ_[p] → M, Continuous f ∧ ∀ n : ℕ, f n = g ^ n

theorem natExt [T2Space T] {f g : ℤ_[p] → T} (h : ∀ n : ℕ, f n = g n) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : ∀ x, f x = g x :=
  fun x => PadicInt.denseRange_natCast.induction_on x (isClosed_eq a b) h

variable [ZPow p M]
def pw (g : M) : ℤ_[p] → M := (ZPow.ex g).choose
@[fun_prop] theorem continuous_padicPow₃ (g : M) : Continuous fun x : ℤ_[p] => pw g x := (ZPow.ex g).choose_spec.1
@[simp] theorem padicPow_natCast₅ (g : M) (n : ℕ) : pw g (n : ℤ_[p]) = g ^ n := (ZPow.ex g).choose_spec.2 n
@[simp] theorem padicPow_zero₃ (g : M) : pw g (0 : ℤ_[p]) = 1 := by rw [← Nat.cast_zero, padicPow_natCast₅, pow_zero]
@[simp] theorem padicPow_one₄ (g : M) : pw g (1 : ℤ_[p]) = g := by rw [← Nat.cast_one, padicPow_natCast₅, pow_one]

variable [T2Space M] [ContinuousMul M]
@[simp] theorem one_padicPow₂ : ∀ x : ℤ_[p], pw (1 : M) x = 1 := natExt (by simp)
end ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
