import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.TotalSpace
import GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Tests FormsAsCovers.Near
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Near.Copy (whole)

variable {P Q : Type} [Divisors P] [Divisors Q] {d : ℕ} [NeZero d] {H Z : P × ℝ → ℝ} {ρ σ : Q → P × ℝ} {G G' u : Q → ℝ} {N c : ℝ}

def Class.change (ζ : Class P) (V : P → ℝ) (ρ σ : Q → P × ℝ) (j : ℕ) : Tests.Poly Q := (ζ.line V j).rename (· ∘ ρ) - (ζ.line V j).rename (· ∘ σ)

variable (H Z ρ σ N) in
def Exceeds (T : Sheaves Q) : Prop := ∀ φ ∈ ({ρ, σ} : Set _), (2 : ℝ) • T.H - H ∘ φ ∈ T.Nef ∧ T.H - N • Z ∘ φ ∈ T.Nef

end FormsAsCovers.Summit.Exact

namespace FormsAsCovers.Summit.Total
open Filter Topology NumberField
open Grand (HasField Fld Arith resGL)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Exact (TubeFamily Suite Pulls Exceeds modelConstantsCost theory)
open FormsAsCovers.Near.Line (pt)

variable {n k d o N₁ : ℕ} [HasField n] [NeZero n] [NeZero d] [NeZero N₁] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L]
  {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {X : Surface L n} (T : Total 𝓖 𝓗 X)

theorem tendsto_resGL : Tendsto (fun g : Special n => resGL n g.toGL) (𝓝 1) (𝓝 1) :=
  (Continuous.comp (g := resGL n) (by apply Grand.continuous_restrictScalarsGL) Matrix.SpecialLinearGroup.continuous_toGL).tendsto' _ _ (by simp)

theorem isMoved (s g) : Exact.Slope.Moved (T.moved k) (resGL n g.toGL) (T.translate k s 1) (T.translate k s g) :=
  ⟨T.pulls_translate s 1, T.pulls_translate s g, T.moved_translate s g, fun _ => rfl⟩

variable {J : Type} {δ : ℝ} {κ : Exact.TheoryConstantsCost} {tubes : TubeFamily N₁ (T.moved k) δ} {V : Exact.Positions T.P k → ℝ} {F : J → FormsAsCovers.Tests.Global.Lattices n N₁ → ℝ} (S : Suite tubes V F o κ)

variable (le : modelConstantsCost d ≤ κ) (s : ℝ) {Γ : Set (Special n)} (count : Γ.Countable)
include le count

omit le count in
example (A : T.counted.Atlas) : Model (T.P × ℝ) (2 * Grand.frank n - 1 + 1 + 1) := A.model.line

end FormsAsCovers.Summit.Total
