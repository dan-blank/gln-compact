import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.SlowlyGrowingDepths

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc pr Indep finsetBoxSum)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open MumfordTateTateForms.AS (hd)
open PeriodBoundJetGap (Fld)
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}

abbrev JointlyUniformMod {σ : Type} [Fintype σ] {m : ℕ} [NeZero m] (E : σ → NameSampleSpace → ZMod m) : Prop := JetTheory.Unif fun ω α => E α ω
namespace Cx
variable (c : Cx A T x) {σ : Type} [Fintype σ]
def a₂ : MonomialBoxLevel c.b c.V := c.lv (c.sc 2) (c.sc 2) (c.sc 2)
variable {c}
variable (c)
end Cx
end JetModuleSystems.S
