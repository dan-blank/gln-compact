import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ValueFromBracket
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.GenericHypotheses

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime

open CategoryTheory Filter Finset
open Transport.Frame (rowModuleFunctor)
open Generic (Casts Shadow error window reach koszul)
open Grand.Limit (Divisors)
open GaussianFoundations.Laurent (Op)

local notation "Cvx" => Grand.Limit.IsConvex

namespace Lift

open RamanujanBound RamanujanBound.Axes Transport Robustness.Ranks
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)

section

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  [Ring R] [Algebra ℚ R] [BigLength R] {κ : Kind 𝒜} {h : G} {U V : GrMod 𝒜 (ModuleCat.{0} R)} {η δ v e : ℝ} {t : 𝔸.Mod R → ℝ}

theorem rounds_back {M} {E : 𝔸.Mod R} (k : Casts U V κ h K δ) (pos : 0 ≤ δ) (x : Casts V ((rowModuleFunctor _ _).obj M) κ h K η) (y : Generic.IsNear κ h K M E η) :
    Casts U ((rowModuleFunctor _ _).obj M) κ h K (δ + η) ∧ Generic.IsNear κ h K M E (δ + η) :=
  let ⟨a, f, p⟩ := k; let ⟨b, g, q⟩ := x
  ⟨⟨a, f.comp g, fun n m => (error_then (f.app _) (g.app _) (a (Generic.rung m).2) (b (Generic.rung m).2) (Generic.hasRows_rowModule _ _)).trans (add_le_add (p n m) (q n m))⟩,
    near_iso y (.refl _) (le_add_of_nonneg_left pos)⟩

theorem RoundingTestNear.forth (w : RoundingTestNear κ h U t (δ + η) v e) (k : Casts U V κ h (reach r) δ) (pos : 0 ≤ δ) : RoundingTestNear κ h V t η v e := fun _ _ x y => (rounds_back k pos x y).elim (w ·)

end

variable {B : Ground} {P : Type} [Divisors P] {d K : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} {split : B.SplitsAt tripleUltrafilter}
  {z W Φ a b h : Deg H} (c : B.Cell tripleUltrafilter) [Algebra ℚ (Op A.L)] [∀ m, Algebra ℚ (Op (c.Λ m).L)] {δ η : ℝ}

end Lift

end FormsAsCovers.Summit.Prime
