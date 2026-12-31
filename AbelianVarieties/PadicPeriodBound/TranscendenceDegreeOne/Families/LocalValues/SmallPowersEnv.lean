import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ValuesAtPoint
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.QuotientCardinality

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt MumfordTateTateForms.LU
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
variable {π : c.Pt p} {ι : ExponentialSizeIndexSets c.b}
theorem Cx.Pt.red (π : c.Pt p) (j) : MumfordTateTateForms.LU.Red (π.o.k j) (π.r j) _ (π.o.π j) := ⟨(π.o.fin j).1, (π.o.fin j).2.1, mem_closure_unitBall_iff _, π.o.surj j, π.o.ker j⟩
theorem Cx.Pt.nearlyInvertible_small_prime_pow {m : ℕ → ℕ} (h : Lil c.b (m ·) (π.r ·)) : π.w.S.AsymptoticMatrixCondition (ι := ι) (κ := ι) fun j => (p : π.o.O j) ^ m j • 1 :=
  UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨.refl _, squeeze_zero (fun j => div_nonneg (sub_nonneg.2 (π.w.S.rk_le _).1) (ι.pos j).le) (fun j => by
    have := le_log_card_range_pow_smul_div_log_card (m := m j) (π.red j) (ι.ι j)
    rw [← π.w.rk] at this
    rw [div_le_iff₀ (ι.pos j)]; linarith) h⟩
end TranscendenceDegreeOne.E
