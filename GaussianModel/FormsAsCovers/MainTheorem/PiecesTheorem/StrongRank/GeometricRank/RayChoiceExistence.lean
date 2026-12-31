import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.TopModel
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Main
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.PieceTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology RamanujanBound RamanujanBound.Axes Transport Model Model.Over Yoneda
open Summit.Main (Given Choices choices)
open Grand.Limit (Divisors majorant)
open GaussianFoundations.Laurent (Op OpField)
open Fibres (sharp polars)
open FormsAsCovers.Shear (tw)

local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P : Type} [Divisors P] {d m M : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Grand.HasField m]
  [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld m))] [NeZero M] [NeZero m] {pr : P → Graph.Pair m} {F : Tests.Global.Lattices m M → ℝ} {σ : ℝ} {V : P → ℝ}
  {R : Generic.PullbackFormula V pr F σ} {ξ : Tests.Poly P} {z W : Deg H}

structure IsRooted (R : Generic.PullbackFormula V pr F σ) (ξ : Tests.Poly P) (z W : Deg H) (t : Generic.Test (X.self.all.axes H)) : Prop where
  finite : ∃ L, IsFinite X.self L R ξ z W t
  above (Y : X.Over) : ∃ u L, IsFinite Y L R ξ z W u ∧ ∀ {K : Type} [Ring K] [Algebra ℚ K] [BigLength K] {h} {j : ℕ} {E : (Y.all.axes H).Mod K}, IsAmple (Y.all.rich H) h →
    (Generic.kind Y z (j • W)).Has h E → t ((Generic.intoGround Y H).cx E) = u E

theorem IsFinite.twisted {L t} (k : IsFinite Y L R ξ z W t) (o) : letI u : Generic.Test (Y.all.axes H) := fun K _ _ _ E => t ((tw _ K o).obj E)
    (∃ L, Generic.IsBounded Y z W u L) ∧ ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → Generic.IsNatural (Y.all.rich H) (Generic.kind Y z (b • W)) h u := by
  obtain ⟨K, dom⟩ := ((IsAmple.polar (A := Y.all.rich H)).eventually o).exists
  refine ⟨⟨|L| * cost d K, fun b h am K _ _ _ E has => (k.bounded b am K _ (has_twist am has o)).trans ?_⟩, fun b _ am => natural_twist (k.natural b am) am subset_rfl o⟩
  rw [mul_assoc, ← size_polar, ← size_polar]
  exact mul_le_mul (le_abs_self L) (size_tw (Y.all.rich H).mem dom E) (size_nonneg ..) (abs_nonneg L)

set_option maxHeartbeats 1600000 in
open Grand.Variety in
theorem _root_.FormsAsCovers.Summit.Prime.Term.RegularPieceModule.exists_rayChoice_of_isRooted {t} (k : IsRooted (X := X) R ξ z W t) {ω : Term.Windows} {h : Deg H} (𝔸 : Ends.Scalars X.self (ω.step • h))
    (divides : ∀ Y : X.Over, Products.Lat.Divides Y (rooted Y <| 𝔸.x ·) ↑(ω.step • h) (d • (ω.step • h).1)) (am : IsAmple (X.self.all.rich H) (ω.step • h))
    (eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ (ω.step • h).1) (o) : ∃ l > 0, ∀ {Y : X.Over} {K : Type} [OpField K] [Consts Y.C K] [Serves Y.C K] {S : Exchange Y.C K} {T : NearSectionPair H S} {B : Ground}
      {A : B.Tame tripleUltrafilter} {N : Sites T A} {E : Y.Mod H} {Z : Products.GradedSubmodules E} {g s} {U : Term.Piece N Z ω g h s} {j} (Λ : Term.RegularPieceModule U j) {n Φ β} {y : Subring.center X.self.Ring},
      U.axes.x = (rooted Y <| 𝔸.x ·) → Generic.reach d ≤ n → Sites.IsSuited z W Φ Λ.R β → IsUnit y ∧ y.1 ∈ X.self.all.sec ↑(Φ - z) → (Λ.inner.allPoles N.splits).Mem (Φ - z) (rooted Y y) →
        ∃ a : Λ.AdaptedRay n, (a.𝔸 = 𝔸 ∧ a.Θ.z = z ∧ a.Θ.W = W ∧ a.Θ.Φ = Φ ∧ a.Θ.β = β ∧ a.Θ.y = y) ∧ Twists a.Θ.D z o R.1 ξ l ∧ Twists a.Ξ.D z o R.1 ξ l := by
  obtain ⟨_, finite⟩ := k.finite
  obtain ⟨⟨_, le⟩, natural⟩ := finite.twisted o
  obtain ⟨l, l0, ray⟩ := le.exists_ray natural 𝔸 am eff finite.unit.1 finite.unit.2
  refine ⟨l, l0, fun {Y K _ _ _ S T B A N E Z g s U j} Λ n Φ β y image wide suit unit pole => ?_⟩
  obtain ⟨u, _, upper, same⟩ := k.above Y
  obtain ⟨Θ, ⟨axes, rfl, rfl, rfl, rfl, rfl⟩, test⟩ := ray β wide ⟨suit.dom.1, suit.dom.2⟩ suit.unit.2 suit.dom.nef unit
  obtain ⟨Ξ, high⟩ := Θ.exists_above (inv_pos.2 l0) (upper.twisted o).2 fun {b _ _ _ _ _ _} am has => by
    rw [test, ← same am (has_twist am has o)]
    exact congrArg _ (finite.swap (𝒵 := {b • Θ.W}) _ am (by rwa [Robustness.Link.Wide.kindOf, Set.image_singleton, Set.image_singleton]) rfl o)
  exact ⟨⟨Θ, Ξ, 𝔸, axes, image, divides, suit, pole⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun K _ _ _ => ⟨_, finite.sums K, fun E => (eq_inv_mul_iff_mul_eq₀ l0.ne').1 (test K E) |>.symm⟩,
    fun K _ _ _ => ⟨_, upper.sums K, fun E => (eq_inv_mul_iff_mul_eq₀ l0.ne').1 (high K E) |>.symm⟩⟩

end

variable (G : Given)

end FormsAsCovers.Summit.Prime.Strong
