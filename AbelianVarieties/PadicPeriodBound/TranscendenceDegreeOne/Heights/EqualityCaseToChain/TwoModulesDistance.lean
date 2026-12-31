import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.SumOfCopies
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ValuesAtPoint
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part04

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.UltrafilterModuleSystem (uniformIntegrable_blocks_iff isDirectSum_lim_of_unifIntegrable)
open X (lw)
namespace FP
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ μ ν ν' : ExponentialSizeIndexSets b} {e : ∀ j, ν'.ι j ↪ ν.ι j}
variable {x z : S.X (ι.mul ν)} {x' z' : S.X (ι.mul ν')}
variable {c : ∀ j, ℕ → (S.M j).Sub Unit} {n : ℕ → ℕ} (g : GrW S c n)
theorem two_eq {θ : Mat R (ι.mul μ) κ} (q : S.AsymptoticMatrixCondition θ) {w w' y y'} (h : S.op θ w = S.cp 1 y) (h' : S.op θ w' = S.cp 1 y') :
    dist y y' = dist w w' ∧ dist (g.D.red y) (g.D.red y') = dist (g.D.red w) (g.D.red w') := by
  have q' : g.S'.AsymptoticMatrixCondition θ := by simpa only [UltrafilterModuleSystem.AsymptoticMatrixCondition, g.rk] using q
  have o : ∀ x, g.D.red (S.op θ x) = g.S'.op θ (g.D.red x) := ((gradingProjectionStatement_holds g.D).op _ _ θ q').2
  have k : ∀ x, g.D.red (S.cp (ι := ι) (ν := μ) 1 x) = g.S'.cp 1 (g.D.red x) := (gradingProjectionStatement_holds g.D).cp _ _ 1
  exact ⟨by rw [← ((lw S).op_iso _ q).1.1.dist_eq w, h, h', ((lw S).cp_iso 1).1.dist_eq],
    by rw [← ((lw _).op_iso _ q').1.1.dist_eq (g.D.red w), ← o, ← o, h, h', k, k, ((lw _).cp_iso 1).1.dist_eq]⟩
theorem op_gr {θ : Mat R (ι.mul μ) κ} (q : S.AsymptoticMatrixCondition θ) {d d'} {ρ : Rg G ι} {ρ' : Rg G κ} (f : IsConstantOnFibres d ρ) (f' : IsConstantOnFibres d' ρ')
    (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ y z, θ j y z ≠ 0 → d j y.1 = d' j z ∧ ρ j y.1 = ρ' j z) {w y} (h : S.op θ w = S.cp 1 y) :
    S.op θ (S.gr d' ρ' w) = S.cp 1 (S.gr d ρ y) := by
  rw [← (lw S).grading_copies_compat d (fun j a => d j a.1) ρ (fun j a => ρ j a.1) 1 1 f (fun j _ _ => f j _ _) (fun _ _ _ _ => .rfl) (fun _ _ _ => by simp), ← h]
  exact ((lw S).gr_op (κ := ι.mul μ) d' _ ρ' _ θ θ f' (fun j _ _ => f j _ _) q (k.mono fun j a => ⟨fun y x => ⟨fun l => by_contra fun n => l.ne (a y x n).1, by
    split_ifs with u; exacts [rfl, by_contra fun n => u (a y x n).1]⟩, fun y x n => (a y x n).2⟩) w).symm
end
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
def ch1 : Chain := ⟨fun _ => _, 1, fun _ => plus_ker (Y := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩, fun _ => one_pos⟩
end FP

end TranscendenceDegreeOne.E
