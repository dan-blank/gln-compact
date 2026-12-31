import GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds
import GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.KoszulHomologyLength
import GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.GeneratorProducts
import GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Modules

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Variety RamanujanBound RamanujanBound.Axes Transport Filter Topology MulOpposite Set
open Grand.Limit (Divisors IsConvex)
open Summit.Near (EvenSiteBaseChange)
open GaussianFoundations.TestsBoundedBy (spare)
open Weak (Degrees Rows)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}

section
variable {H : (convex P).Convex} (𝕋 : EvenSiteBaseChange Y)

variable {𝕋}

structure Hall {F : Type} [OpField F] {G : Degrees H} {n} (R : Rows F G n Y.all.sec) (a v : Deg H) (ω : ℝ) : Prop where
  unit : R.Kernels a v ω
  large : ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃ι : Type⦄ [Fintype ι] ⦃s : ι → Y.Ring⦄, Weak.NearlyFixed H ε s →
    ∀ (Ξ : Matrix (Fin (n a)) (Fin (n a)) F) ⦃Z : Submodule Fᵐᵒᵖ (ι → F)⦄ ⦃Λ ρ : ℝ⦄, (∀ i, s i ∈ Y.all.sec v) → 0 < Λ →
    Rk ⊤ Z < .ofReal (Λ * ρ) → ∃ c ∈ Z, Mx.rk (R.act a a 1 * Ξ.map od) * (excess Y.C Λ (range (Y.fn <| s ·)) ∅ - ρ) ≤
      Mx.rk ((∑ i, op (ev (c i)) • R.act a (a + v) (s i)) * Ξ.map od) + ω

variable (𝕋 H) in
structure Bed where
  {G : Degrees H}
  {n : Deg H → ℕ}
  R : Rows 𝕋.base.C G n Y.all.sec
  smul {a b : Deg H} {s : Y.Ring} (g : 𝔖) : s ∈ Y.all.sec ↑(b - a) → R.act a b (g • s) = spare g • R.act a b s
  const (a : Deg H) (c) : R.act a a (Y.const c) = ev (𝕋.change.j (.mk late c)) • R.act a a 1
  hall ⦃a : Deg H⦄ : IsAmple (Y.all.rich H) a → ∀ ω > 0, ∃ δ > (0 : ℝ), ∀ x ∈ Icc (-δ) δ, ∀ θ ∈ Ioc 0 δ, Hall R (a + x • (convex P).polar H) (θ • (convex P).polar H) ω
  good {a : Deg H} : Weak.ample H a → G a := by first | exact id | exact fun _ => trivial

variable (𝕋) in
abbrev stage {h : Deg H} (am : IsAmple (Y.all.rich H) h) (κ : Ranks.Kind (Y.all.deg H)) : Ranks.Stage d := ⟨⟨Y.all.rich H, ⟨𝕋.base.Cᵐᵒᵖ⟩⟩, Transport.Frame.moves Y H, h, am, κ⟩

structure Covers (Γ : Bed H 𝕋) (D : Set (P → ℝ)) (h : Deg H) (N : ℕ) (η : ℝ) (M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)) : Prop where
  onto : ∃ (M' : _) (ι : _) (p : M' ⟶ (Transport.Frame.rowModuleFunctor _ _).obj M), Γ.R.IsRowMatrixModel M' ι ∧ ∀ n ∈ Icc 1 N, Rk ⊤ (p.app (n • h)).hom.range ≤ .ofReal η
  flaw : ∃ 𝔸 : Axes (Y.all.deg H) d, 𝔸.h = h ∧ ∀ n ∈ Icc 1 N, Ranks.koszulHomologyLength₃ 𝔸 M (n • h) ≤ η
  small : AreSmall Y D ((N : ℝ)⁻¹ • h)
  kills ⦃g : Deg H⦄ : g.1 ∈ D → ∀ n ∈ Icc 1 N, M.act (n • h) (n • h + g) (Y.all.of g 1) = 0

end

variable {ι : Type} (𝒰 : Ultrafilter ι) {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} (h : ∀ i, Deg (H i))

def IsUniform (N : ℕ) (Γ : ∀ i, Bed (H i) (𝕋 i)) : Prop := ∃ B, ∀ ω > 0, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ i in 𝒰, ∀ x ∈ Icc (1 : ℝ) N,
  (Γ i).R.dim (x • h i) ≤ B ∧ Hall (Γ i).R (x • h i) (θ • h i) ω

structure IsTrue (D : ι → Set (P → ℝ)) (N : ℕ) (m : ℝ) (Q : ∀ i, (𝕋 i).base.flat.Cx (H i)) : Prop where
  deep : Hodge.HasDeepSizeBound (Y := fun i => (𝕋 i).base.flat) 𝒰 h Q
  size : ∀ᶠ i in 𝒰, size (h i) (Q i) ≤ N * m
  bound ⦃t : ∀ i, Test (H i)⦄ ⦃a ε : ℝ⦄ : Deep X 𝒰 t D h a → 0 ≤ a → 0 < ε → ∀ᶠ i in 𝒰, |value (t i) (Q i)| ≤ N * a * Transport.size (h i) (Q i) + ε

end FormsAsCovers.Summit.Robustness.Values
