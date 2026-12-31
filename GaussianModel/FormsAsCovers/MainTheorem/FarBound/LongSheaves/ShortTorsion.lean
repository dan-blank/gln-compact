import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Slices
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Transport ZeroObject
open Transport.Frame hiding turns_of_rk
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Rate (Moves Commutes)
open FormsAsCovers.Rate.Fast (abs_proj)
open FormsAsCovers.Tests.Mods (Avoids avoidsClass res)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {g h : G} {α β δ ε C : ℝ} {X E : 𝔸.Mod R} {z : Fin (r + 1) → ℂ} {y : Axes.Form 𝒜}

theorem turns_of_rk {σ : Stability (𝔸.Mod R)} {F} (pos : 0 < ε) (small : ε ≤ π / 2) (h : ∀ θ X, σ.rk θ (F X) = σ.rk θ X) : σ.Turns σ.toSlicing F ε := by
  have key {u v E} (Q : ℝ → Prop) (k : σ.Between u v E) (near : ∀ s, u ≤ s → s ≤ v → ∃ φ, Q φ ∧ |φ - s| ≤ π / 2 - ε) : (∀ φ, Q φ → σ.rk φ E ≤ 0) → IsZero E := by
    obtain l | l := le_total v u; · exact fun _ => k.isZero l
    refine k.induction (P := fun E => (∀ φ, Q φ → σ.rk φ E ≤ 0) → IsZero E) (w := ε / 2) (by positivity) l (fun s t E a b c _ k z => by_contra fun n => ?_)
      fun _ A _ B t a b z => t.1.isZero (a fun φ m => by linarith [z φ m, σ.rk_cuts (θ := φ) t, σ.rk_nonneg φ B])
        (b fun φ m => by linarith [z φ m, σ.rk_cuts (θ := φ) t, σ.rk_nonneg φ A])
    obtain ⟨φ, m, l⟩ := near s a (b.trans c)
    obtain ⟨_, _⟩ := abs_le.1 l
    exact (σ.proj_pos (θ := φ) (b := t) k.mono n).not_ge (σ.rk_eq_proj (θ := φ) k.mono ▸ z φ m)
  refine ⟨fun θ X k => isZero_hi.1 ?_, fun θ X k => isZero_lo.1 ?_⟩ <;> obtain ⟨_, -, l⟩ := σ.exists_between (F X)
  · exact key (θ + π / 2 ≤ ·) (l.2.between_hi _) (fun s _ _ => ⟨s + π / 2 - ε, by angles, abs_le.2 ⟨by angles, by angles⟩⟩)
      fun φ m => (σ.rk_hi_le ..).trans ((h ..).trans (σ.rk_of_below k m)).le
  · exact key (· + π / 2 ≤ θ) (l.1.between_lo _) (fun s _ _ => ⟨s - π / 2 + ε, by angles, abs_le.2 ⟨by angles, by angles⟩⟩)
      fun φ m => (σ.rk_lo_le ..).trans ((h ..).trans (σ.rk_of_above k m)).le

variable [Module ℝ G] {A : Rich 𝔸} (f : IsSharp A h C z σ) (M : Moves 𝒜 .univ) (pos : 0 < δ) (d : Dom A (δ • h) g) (nef : y.g ∈ A.nef)
include f pos d nef

end FormsAsCovers.Summit.Far.Long
