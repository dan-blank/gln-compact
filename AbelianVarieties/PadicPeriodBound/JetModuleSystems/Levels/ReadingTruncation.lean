import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.TwoLevels

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open MumfordTateTateForms.AS (Ser Aux CentreVariables cv hd)
open PeriodBoundJetGap (Fld)
local notation "ℤi" => GaussianInt
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
namespace Cx
variable (c : Cx A T x)
abbrev O (a : MonomialBoxLevel c.b c.V) := amb (one c.b) a
def qi (v : Win c.F) (d j : ℕ) : c.Zn j := Ring.inverse (pw v d j : c.Zn j)
def IsY (i : ℕ) (y : c.K.X (one c.b) c.a₁) : Prop := y ∈ c.HeightIndexedElementSet (fun j => c.D j / c.D₁ j) _ ∧ c.K.St _ (c.kp i) y ∧ ∀ᶠ v in c.most,
  c.red v y = (c.pl v).kk _ (c.un' fun j => frm 1 (c.qi v (2 * k) j • 1)) (c.red v (c.hat c.a₁ 0 i))
def ys (i : ℕ) := @epsilon _ ⟨0⟩ (c.IsY i)
variable {c}
variable (c)
end Cx

end JetModuleSystems.S
