import GaussianModel.FormsAsCovers.Sheaf.Irregularity.KoszulLength
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.RoundingOnCones
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.GradedTests
import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ProjectiveSpaceAndLines

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines RamanujanBound.Descent Grand Grand.GradedComplexes Blur.Letters ZeroObject
open scoped ENNReal

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜'] {r' : ℕ}
  {𝔸' : Axes 𝒜' r'} {R : Type} [Ring R] [BigLength R] {b l : ℕ} {C : ℝ}

variable (𝔸) in
structure Heights (P : GradedModule₂ 𝒜 R → Prop) (φ : ℕ → GradedModule₂ 𝒜 R → ℝ) (b l : ℕ) (C : ℝ) : Prop where
  quot (k) {T : ShortComplex (GradedModule₂ 𝒜 R)} : T.ShortExact → P T.X₁ → P T.X₂ → P T.X₃ → φ k T.X₃ ≤ φ k T.X₂ + φ (k + 1) T.X₁
  near (k) {M N η} {f : M ⟶ N} : P M → P N → IsNear 𝔸 b f η → φ k N ≤ φ k M + C * η
  regular (k) {M} : P M → IsRegular 𝔸 M → φ k M = 0
  top {M} : P M → φ l M = 0

theorem Heights.pull {P P' φ} {c : ℝ} (h : Heights 𝔸' P' φ b l C) (Ψ : GradedModule₂ 𝒜 R ⥤ GradedModule₂ 𝒜' R) [Ψ.Additive]
    (exact : ∀ {T : ShortComplex _}, T.ShortExact → (T.map Ψ).ShortExact) (mem : ∀ {M}, P M → P' (Ψ.obj M))
    (regular : ∀ {M}, IsRegular 𝔸 M → IsRegular 𝔸' (Ψ.obj M)) (near : ∀ {M N η} {f : M ⟶ N}, IsNear 𝔸 b f η → IsNear 𝔸' b (Ψ.map f) (c * η)) :
    Heights 𝔸 P (fun k M => φ k (Ψ.obj M)) b l (C * c) :=
  ⟨fun k _ t x y z => h.quot k (exact t) (mem x) (mem y) (mem z), fun k _ _ η _ x y n => mul_assoc C c η ▸ h.near k (mem x) (mem y) (near n),
    fun k _ x y => h.regular k (mem x) (regular y), fun x => h.top (mem x)⟩

end FormsAsCovers.Sheaf
