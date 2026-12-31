import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.TwoModulesDistance
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt X
namespace FP
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
  [Fact l.Prime] {s : Bse c p} {ϱ : ℕ} (T : GaloisSheetClassesAndTurns s.π s.lam ϱ) {Λ : s.π.Loc} (o : ∀ j, Function.Surjective (Λ.sh j)) (a : Fin T.m)
def rtE {j : ℕ} (h : c.AffineMapsAtLevel j) : Equiv.Perm (c.F₁.ι j) := ((c.eF j).trans ((Equiv.mulRight (PeriodBoundGradedLattices.unitOrOne₂ h)).trans (c.eF j).symm)).prodCongr (.refl _)

theorem class_sheets_index_map_property {b : Base} {ι ν : ExponentialSizeIndexSets b} (ρ : RenamingFamily ν) (t : ∀ j, ι.ι j → ν.ι j) : IsConstantOnFibres (G := CoverAuxTypeFamily) (fun j x => (equivFin _ (t j x) : ℕ)) fun j x => ρ j (t j x) :=
  fun j _ _ e => congrArg (ρ j) ((equivFin _).injective (Fin.ext e))
end FP
end TranscendenceDegreeOne.E
