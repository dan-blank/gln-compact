import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeRows
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Regrading
import GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites
import GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Bridge Far.Halves Tests.Filtration
open Grand.Variety (late)
open Transport (IsAmple)
open scoped Grand.Volume

abbrev Level := (ℕ × ℕ) × ℕ

def pairs : Ultrafilter (ℕ × ℕ) := late.bind fun i => late.map (i, ·)
def levels : Ultrafilter Level := pairs.bind fun i => late.map (i, ·)

theorem eventually_pairs {p : ℕ × ℕ → Prop} : (∀ᶠ q in pairs, p q) ↔ ∀ᶠ i in late, ∀ᶠ n in late, p (i, n) := .rfl
theorem eventually_levels {p : Level → Prop} : (∀ᶠ q in levels, p q) ↔ ∀ᶠ i in pairs, ∀ᶠ n in late, p (i, n) := .rfl

@[simp] theorem map_levels : levels.map Prod.fst = pairs := Ultrafilter.ext fun s => (eventually_levels (p := (·.1 ∈ s))).trans (by simp only [eventually_const]; rfl)

abbrev pairLevelIndexing : LevelIndexing (ℕ × ℕ) := ⟨Prod.fst, Prod.snd⟩

theorem runs : pairLevelIndexing.Runs (levels.map Prod.fst) := map_levels ▸ ⟨fun s m => (eventually_pairs (p := (·.1 ∈ s))).2 (by simpa only [eventually_const] using! m),
  fun j => eventually_pairs.2 (.of_forall fun i => Nat.hyperfilter_le_atTop (eventually_ge_atTop (j i)))⟩

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P₀ P : Type} [Divisors P₀] [Divisors P] {d₀ d : ℕ}
  [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} (half : Half X₀ X π) (Q : ℕ → P₀ → ℝ) (H : (convex P).Convex)

variable (X) in
abbrev sectional : Sectional X (X.self.all.deg H) := 
  ⟨(Variety.ev.comp X.self.fn).comp X.self.all.value, (Deg H).subtype.toAddMonoidHom, fun m => ⟨_, Summit.Model.Over.toEven_mem (value_mem m), Summit.Model.Over.fn_toEven ..⟩⟩

def under (Z : P → ℝ) : Set (P → ℝ) := {E ∈ half.cone | ∃ n : ℕ, E ≤ n • Z}

structure IsBase (Z : P → ℝ) : Prop where
  out : ∃ s : Finset (P → ℝ), (∀ u ∈ s, half.Common u) ∧ span₀ id s = Z
  mem : Z ∈ half.cone
  slopes : ∃ D E, IsConvex D ∧ E ∈ half.cone ∧ majorant ≤ π D + E ∧ ∀ b ≥ (0 : ℝ), ∀ c ≥ (0 : ℝ), b • π half.B.Z + c • E ∈ under half Z
  polytope (D) : IsPolytope D → 0 ≤ D → half.polytope D ∈ under half Z
  big : Tendsto (fun n : ℕ => X.vol (X.first + (n : ℝ) • Z)) atTop atTop

structure Rays where
  Z : Deg H
  base : IsBase half Z
  (h ω : ℕ × ℕ → Deg H)
  ample (i) : IsAmple (X.self.all.rich H) (h i)
  big : X.IsBig H
  nef (i) : IsConvex (ω i).1
  le (i) : 0 ≤ (ω i).1 ∧ π (Q i.2) ≤ (ω i).1 ∧ (h i).1 ≤ (ω i).1
  below : ∀ a > (1 : ℝ), ∀ᶠ i in pairs, ∃ m, half.Below (ω i) (a • π (Q m))
  k : ℕ
  scale : Level → ℕ
  top (i) : Tendsto (scale ⟨i, ·⟩) late atTop

namespace Rays
variable {half Q H} (R : Rays half Q H)

abbrev row (b : ℕ) (q : Level) : Deg H := (b * R.scale q : ℝ) • R.Z

theorem vol_pos {h : Deg H} (big : X.IsBig H) : IsAmple (X.self.all.rich H) h → 0 < X.vol h
  | am@⟨t, p, l⟩ => lt_of_lt_of_le (by rw [X.vol_smul H.2 p.le]; exact mul_pos (pow_pos p d) big.pos)
    ((Summit.Model.Effective.of_convex (X := X) l).vol_le (A := t • H.1) (B := h.1) (Divisors.smul_mem p.le H.2) am.nef)

variable (B : half.AveragingModelData c.M.X Q) (F : Level → Type) [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] (U : Set (X.self.all.Alg H)) (Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H)))

end Rays
end FormsAsCovers.Summit.Robustness.Whole
