import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.OddRowSpanning
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.LatticeVolumes
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.MonomialCombinations

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open GaussianFoundations.Galois
open scoped Grand.Volume
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

theorem alike_empty {Y : X.Over} {H} (p Q Z : Deg H) (𝓕 J 𝓑 ε) (M : Bool → Y.Mod H) (R) : Alike p Q Z 𝓕 J ∅ 𝓑 ε M R := ⟨nofun, nofun⟩

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n} {P₀ : Type} [Divisors P₀] {d₀ : ℕ} [NeZero d]
  {X₀ : Summit.Model P₀ d₀} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Far.Halves.Half X₀ X π} {Q : ℕ → P₀ → ℝ} {H : (convex P).Convex} (R : Robustness.Whole.Rays half Q H)
  (B : half.AveragingModelData 𝔠.M.X Q) {k : ℝ} (z : 0 < k)

variable (F : Robustness.Whole.Level → Type) [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] (U : Set (X.self.all.Alg H)) (Z : Robustness.Whole.Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H)))
  {N : ℕ} (N0 : 0 < N) {𝓑 : Finset ℕ} (mem : ∀ t ∈ Finset.Icc 1 N, t * R.k ∈ 𝓑)

structure Geometry (k x y : ℝ) where
  base : Polarises (2 * frank n - 2) X R.Z
  deep : ∀ E ∈ half.cone, ∃ x ≥ (0 : ℝ), X.Effective (x • R.Z.1 - E)
  deg (j : ℕ) : π (Q j) ∈ Deg H ∧ B.Z.W j ∈ Deg H
  j₀ : ℕ
  close (m : ℕ) : half.Below (π (Q m)) ((2 : ℝ) • π (Q j₀))
  grows : ∃ U, IsConvex U ∧ X.vol U < X.vol (U + π (Q j₀))
  large (q : Robustness.Whole.Level) : 0 < R.scale q
  w : ℕ × ℕ → Deg H
  ample (i : ℕ × ℕ) : IsAmple (X.self.all.rich H) (w i) ∧ 0 ≤ (w i).1
  small : ∀ ε > (0 : ℝ), ∀ᶠ i in Robustness.Whole.pairs, (w i).1 ≤ ε • B.Z.W i.2
  p : Robustness.Whole.Level → Deg H
  le (q : Robustness.Whole.Level) : Cvx (p q - (⟨_, (deg j₀).1⟩ + (k * R.scale q) • R.Z + w q.1))
  pos : 0 < k
  near : x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1

end FormsAsCovers.Summit.Robustness.Covers
