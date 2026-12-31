import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.CoverCarriers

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
open MumfordTateTateForms.AW (VI)
namespace Cx
variable (c : Cx A T x)
abbrev Tau (M : ExponentialSizeIndexSets c.b) := ∀ j (R : Type) [CommRing R], BlockAffineMaps n (c.J j) R → Matrix (M.ι j) (M.ι j) R
variable {c}
variable (c)
def φ (p : ℕ) : PolynomialFractionsAmbient m n := if h : c.Cr < p ∧ p.Prime then (c.crys p h.1 h.2).φ c.C else 1
variable {c} (v : Win c.F)
abbrev l₀ := c.lv (fun j => pw v (2 * k - 1) j * c.D j) (fun j => pw v (2 * k - 1) j * (c.τ j * c.D j)) 1
abbrev hi := c.aD (pw v (2 * k)) 1
end Cx

end JetModuleSystems.S
