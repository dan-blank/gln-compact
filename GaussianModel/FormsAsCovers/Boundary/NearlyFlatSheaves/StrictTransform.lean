import GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.FormalLimit

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Boundary.Tower
open RamanujanBound.Descent (cone ext_cone tri_cone)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {y z u b Y v : Form 𝒜}

section
variable {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {A A' X C W : 𝔸.Mod R} {i j : ℕ} {θ : ℝ}

theorem IsFlat.slight (f : IsFlat σ y.g) : Slight σ 1 y.g := fun _ _ _ a => (f.above a).mono

theorem IsFlat.pow (f : IsFlat σ y.g) (n : ℕ) : IsFlat σ (y ^ n).g := by
  induction n with
  | zero => have e (X : 𝔸.Mod R) := twZero X (a := (y ^ 0).g) (by rw [pow_zero]; rfl); exact ⟨(·.of_iso (e _).symm), (·.of_iso (e _).symm), fun _ X => (σ.proj_additive _).iso (e X)⟩
  | succ n h =>
    have e (X : 𝔸.Mod R) := twAdd X (a := (y ^ n).g) (b := y.g) (c := (y ^ (n + 1)).g) (by simp [add_smul])
    exact ⟨fun b => (f.below (h.below b)).of_iso (e _), fun a => (f.above (h.above a)).of_iso (e _), fun _ X => by rw [← (σ.proj_additive _).iso (e X), f.proj, h.proj]⟩

end

variable [NeZero r] [Module ℝ G] {P : Type} {K : Cox 𝔸 P} {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) {t : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], 𝔸.Mod R → ℝ} {N ε : ℝ}

theorem Nearly.mono {Q Q' : ∀ {R : Type} [Ring R] [BigLength R], 𝔸.Large R → Prop} (h : Nearly y t z ε Q)
    (le : ∀ {R : Type} [Ring R] [BigLength R] {X : 𝔸.Large R}, Q' X → Q X) : Nearly y t z ε Q' :=
  h.imp fun _ => .imp_right fun h n => (h n).imp fun _ => .imp_right fun h R _ _ _ X k q => h R X k (le q)

end FormsAsCovers.Boundary.Flat
