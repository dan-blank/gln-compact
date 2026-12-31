module

public import AbcConjecture.Foundations.Heights.Transfer.ZetaCone
import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanInequalities
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.HadamardValuedLattices
import AbcConjecture.Foundations.JetTheory.PartyGradings.VariableFiltrations
import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabelInvariance
import AbcConjecture.Foundations.Preliminaries.Filtrations.Flat

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {k : ℕ} (hM : M.mass = 1)
set_option linter.unusedSectionVars false

private theorem apart_nodeMat {a b : OnePoint K} (h : a ≠ b) :
    HarderNarasimhan.nodeMat a 0 0 * HarderNarasimhan.nodeMat b 0 1 ≠ HarderNarasimhan.nodeMat a 0 1 * HarderNarasimhan.nodeMat b 0 0 := by
  cases a <;> cases b <;> simp_all [HarderNarasimhan.nodeMat, eq_comm]
private def nodeData {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) (ρ v)) : HarderNarasimhan.Data M k where
  g v := HarderNarasimhan.nodeMat (N v)
  det v := by rw [HarderNarasimhan.det_nodeMat]; exact one_ne_zero
  apart _ _ h := apart_nodeMat (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem injective_nodes (D : HarderNarasimhan.Data M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • HarderNarasimhan.nodeMat (N v) 0) : Function.Injective N := fun v w e => by
  by_contra hvw
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨c', hc'⟩ := hg w
  refine D.apart hvw ?_
  simp only [hc, hc', e, Pi.smul_apply, smul_eq_mul]
  ring

set_option linter.unusedVariables false in
theorem hI_eq (D : HarderNarasimhan.Data M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • HarderNarasimhan.nodeMat (N v) 0)
    {s : K × K} (hs : s ≠ 0) : hI hM N D.z s = (D.h hM).fib s := by
  have ex : ∃ D' : HarderNarasimhan.Data M k, (∀ v, D'.g v = HarderNarasimhan.nodeMat (N v)) ∧ D'.z = D.z :=
    ⟨nodeData (injective_nodes D hg) D.int, fun _ => rfl, rfl⟩
  have same := HarderNarasimhan.hnCurve_fiber_congr ex.choose D (.refl _) 0 (fun v => (ex.choose_spec.1 v).symm ▸ hg v)
    (fun v => by simp [ex.choose_spec.2, Fil.addConst_zero]) (by simp) s 1 one_ne_zero
  rw [hI, dite_eq_left ex]
  simpa [Fil.addConst_zero] using same.symm
private theorem hI_nodeData {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : hI hM N z s = (nodeData hN hz).hn.fib s :=
  hI_eq hM (nodeData hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
open Classical in
private theorem sum_nodes {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := Finset.sum_image hN.injOn

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem hS_eq_hI {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, HarderNarasimhan.IsIntegerLabel (z v) ρ) (s : OnePoint K) : hS p N z s = hI hM N z (HarderNarasimhan.pt s) := by
  choose ρ hz using hz
  rw [hI_nodeData hM hN hz (HarderNarasimhan.pt_ne_zero s)]
  refine JetTheory.hInf_eq_fib p _ _ s _ N (by simp) (fun v => ?_) fun v => (hN.extend_apply z 0 v).symm
  change HarderNarasimhan.nodeMat (N v) 0 0 * (HarderNarasimhan.pt (N v)).1 + HarderNarasimhan.nodeMat (N v) 0 1 * (HarderNarasimhan.pt (N v)).2 = 0
  cases N v <;> simp [HarderNarasimhan.nodeMat, HarderNarasimhan.pt]
theorem hS_lip {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (hS p N z s) (hS p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ HCone.nrm (hS p N z s) ≤ ∑ v, HCone.nrm (z v) :=
  ⟨(JetTheory.hInf_lip p _ _ _ s).trans_eq (by simp only [sum_nodes hN, hN.extend_apply]),
    (JetTheory.nrm_hInf_le p _ _ s).trans_eq (by simp only [sum_nodes hN, hN.extend_apply])⟩
omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : LeveledPartitionPartyModel K) {Γ Δ : Type}
end AbcFoundations.Heights
