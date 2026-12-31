import GaussianModel.RankTwo.SecondReduction.Orbits.Jets.PermutationMatrix

noncomputable section
namespace RankTwoForms.Integers.Orbits.Row
open GaussianFoundations Maass Planes Filter Topology
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {τ : Scale} {Q Z : Width τ} {R : (τ → Qbar) → Prop} {α μ : Type} [Finite μ] {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Ordinary Q R K} {𝒜' : Ordinary Z R K}
  {ℬ : Ordinary (Q.mul Z) R K} [PolyClosed R] [Q.Linear] (x : Row α 𝒜) (e : ∀ i, Nat.card μ * Q i = Z i) (w : 𝒜.Widens ℬ.toActs) (w' : 𝒜'.WidensRight ℬ.toActs)

def widen : Row α 𝒜' where
  pt := x.pt
  powers := x.powers
  small k θ p := by
    have n : Nat.card μ ≠ 0 := fun z => have ⟨i⟩ := τ.𝒰.neBot.nonempty; (Z.pos i).ne (by rw [← e, z, zero_mul])
    have h := x.small k (θ := Nat.card μ * θ) (by positivity)
    rw [show Q.len (Nat.card μ * θ) = Z.len θ from funext fun i => by simp only [Width.len, ← e]; push_cast; ring_nf] at h
    exact ⟨h.1, ((Ordinary.widens_res w).scalar (Ordinary.widensRight_res w') h.1).trans h.2⟩
  apart j k n := by
    have h := (invertibles 𝒜.toActs).pow_mem ⟨x.sub_pow j k, (Lin.Map.injective_iff_surjective _ rfl).1 (x.apart n)⟩ (Nat.card μ)
    simp only [Pi.pow_def, ← pow_mul', e] at h
    dsimp only; rw [w.scalar w' h.1]; exact (Lin.Map.injective_iff_surjective _ rfl).2 h.2

variable [Z.Linear] {D : α →₀ ℝ} {σ b : ℝ}

variable {x} [Infinite α]

end RankTwoForms.Integers.Orbits.Row
