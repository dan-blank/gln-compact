import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Sums
import GaussianModel.SteinbergRankThree.Generation.Modules.Layers
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Ideals
import GaussianModel.SteinbergRankThree.Frames.Conjugates

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Equations Filter Topology
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {Y A Y' A' B : Ω.Sub Unit} {Z : Set Site} {s s' : Set ℝ} {t θ ε δ c : ℝ}

variable (S) in
theorem _root_.SteinbergRankThree.Equations.isCell : ∀ᶠ E in plateau G t, S.IsCell E := by
  filter_upwards [plateau_support S.nhd_mem, plateau_ne_zero] with E s z using ⟨s, z⟩

variable [IsRich Ω]

namespace Symmetries
variable (R : v.Symmetries Φ)

structure Still (θ ε : ℝ) (B : Ω.Sub Unit) : Prop where
  mem : R.field B
  le (φ) : ∃ V ∈ 𝓝 (1 : G), ∀ E : Profile G, tsupport E ⊆ V → E.peak ≤ θ * (R.scaling φ).scale → v.acts E (R.act φ B) (R.act φ B) ≤ ε

variable {R}

theorem Still.act (h : R.Still θ ε B) (χ) : R.Still (θ * (R.scaling χ).scale) ε (R.act χ B) := ⟨R.act.mem χ h.1, fun φ => by
  simpa only [R.act.mul_apply _ _ h.1, R.scale_mul, mul_assoc] using h.le (χ * φ)⟩

namespace Holds
variable (h : R.Holds s t ε Y A)
include h

theorem mono (l : ε ≤ δ) : R.Holds s t δ Y A := ⟨h.1, h.2, fun φ m => (h.le φ m).mono fun _ k => k.trans l⟩

theorem act (χ) (l : ∀ a ∈ s', (R.scaling χ).scale * a ∈ s) : R.Holds s' ((R.scaling χ).scale * t) ε (R.act χ Y) (R.act χ A) :=
  ⟨R.act.mem χ h.1, R.act.mem χ h.2, fun φ m => by
    simpa only [R.act.mul_apply _ _ h.1, R.act.mul_apply _ _ h.2, R.scale_mul, mul_assoc, mul_left_comm] using h.le (χ * φ) (R.scale_mul χ φ ▸ l _ m)⟩

theorem sum (k : R.Holds s t δ Y' A') (y : On Z Y) (a : On Z A) (y' : On Zᶜ Y') (a' : On Zᶜ A') :
    R.Holds s t (ε * exc ⊤ A' + δ * exc ⊤ A) (Y ⊔ Y') (A ⊔ A') := ⟨Class.sup _ h.1 k.1, Class.sup _ h.2 k.2, fun φ m => by
  filter_upwards [h.le φ m, k.le φ m, isCell S] with E l l' e
  have r {A : Ω.Sub Unit} (a : R.field A) : exc ⊤ (R.act φ A) = exc ⊤ A := by simp [exc, PartialRankEmbedding.rk_eq _ a]
  have := exc_nonneg ⊤ A; have := exc_nonneg ⊤ A'
  grw [PHom.map_sup _ h.1 k.1, PHom.map_sup _ h.2 k.2, v.acts_sum_le e (R.field_le (R.act.mem φ h.2)) (R.field_le (R.act.mem φ k.2))
    ((R.act φ).on h.1 y) ((R.act φ).on h.2 a) ((R.act φ).on k.2 a') ((R.act φ).on k.1 y'), r h.2, r k.2, l, l']⟩

end Holds

variable (R) in
inductive Word (θ ε : ℝ) : Set Site → ℕ → Ω.Sub Unit → Ω.Sub Unit → Prop
  | one {Z : Set Site} {B} : Z.Countable → On Z B → R.Still (8 * θ) (ε / 514) B → Word θ ε Z 1 B B
  | mul {Z Z' k k' Y A Y' A'} : Word θ ε Z k Y A → Word θ ε Z' k' Y' A' → Disjoint Z Z' → Word θ ε (Z ∪ Z') (k' + k) (Y ⊓ Y') (A ⊔ A')

end Symmetries

end SteinbergRankThree.Surface.Var
