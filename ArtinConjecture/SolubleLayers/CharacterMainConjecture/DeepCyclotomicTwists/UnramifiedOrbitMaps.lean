import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TwistedMeans
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.AlmostOrthonormalBases
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.ExponentialComparison
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G P.DeRhamPeriods₂
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {H V : Subgroup (Γ p)} {n : ℕ} {θ : Γ p → (Qp p)ˣ}
open Polynomial (nthRootsFinset mem_nthRootsFinset)

theorem IsCyc.one (h : IsCyc H n θ) (hH : IsOpen (H : Set (Γ p))) : ∀ᶠ g in 𝓝 1, θ g = 1 := by
  obtain ⟨k, hk⟩ := h.finite
  have o := hH.mem_nhds H.one_mem
  filter_upwards [o, h.char.2.continuousAt o (((nthRootsFinset (p ^ k) (1 : Qp p)).finite_toSet.diff (t := {1})).isClosed.compl_mem_nhds
    (by simp [char_one h.char]))] with g m n
  exact Units.ext (by_contra fun e => n ⟨(mem_nthRootsFinset (NeZero.pos _) 1).2 (by rw [← Units.val_pow_eq_pow_val, hk g m]; rfl), e⟩)

structure IsPure (n : ℕ) (θ : Γ p →* Qp p) : Prop where
  ker : ∀ g ∈ CyclotomicLevelSubgroup₂ p n, θ g = 1
  fix : ∀ᶠ γ : Γ p in 𝓝 1, θ γ = 1 ∧ ∀ g, γ (θ g) = θ g

end ArtinSoluble.C.Deep
