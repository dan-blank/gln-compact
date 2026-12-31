import GaussianModel.Foundations.Categories.Completion.Basic
import GaussianModel.Foundations.Categories.RescaledCodes.Twists
import GaussianModel.Foundations.Categories.RescaledCodes.PrimeIntervals

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Bridge LimitCategory
variable {P Q : Type} {V : Q → ℕ → DivisorGroup P}

theorem Scattered.eventually (h : Scattered V) {good : P → Prop} (most : ∀ᶠ p in cofinite, good p) (q) :
    ∀ᶠ n in hyperfilter ℕ, ∀ p, 0 < (V q n).1 p → good p := hyperfilter_le_cofinite <| eventually_cofinite.2 <|
  ((eventually_cofinite.1 most).biUnion fun p _ => Set.Subsingleton.finite (s := {n | 0 < (V q n).1 p}) fun _ a _ b => (h.once a b).2).subset
    fun n => by simp +contextual [and_comm]

variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) (τ : ∀ n, Twists (C n) P)

variable (V) in
structure Hidden where
  L : Lin
  [world : World L]
  K : Completion Λ.D L
  τ' : Twists Λ.D P
  twistsTo : Λ.TwistsTo τ τ'
  δ : PrimeDivisors L P
  realizes (s) {W} (h : Spectator W) : Realizes τ' δ (K.chart s h)
  U : Q → L.Div
  nonneg (q) : 0 ≤ U q
  inf : Pairwise fun q q' => U q ⊓ U q' = 0
  tendsto (q) : Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 (ddeg (U q)))
  distAt_le {F X X' Y Y' q} {t ε : ℝ} (s h) : Λ.SubTo (F := F) X Y → Λ.SubTo X' Y' → 0 < t → 0 < ddeg (U q) →
    (∀ᶠ n in hyperfilter ℕ, ∀ p, 0 < (V q n).1 p → (τ n).distance p (t * (ξ n).exp * (V q n).1 p) (X n) (X' n) ≤ ε) →
      distAt (t • U q) (K.chart s h (auxiliaryTransform Y)) (K.chart s h (auxiliaryTransform Y')) ≤ ε

attribute [instance] Hidden.world

end GaussianFoundations.Cat
