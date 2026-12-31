import GaussianModel.AllRanks.Zeta.Main
import GaussianModel.AllRanks.ThetaLift.ZeroDifferences
import GaussianModel.AllRanks.Column.AdelicTestFunctions
import GaussianModel.AllRanks.CuspForms.RankOne
import GaussianModel.AllRanks.CuspForms.Tempered

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open Grand.Jacquet FormsOfAllRanks
open Grand.Column (lift bruhat_lift)
open scoped ComplexConjugate
variable {n : ℕ} [HasField n] {S : Finset (Place (Fld n))} {α : Place (Fld n) → Fin (frank n) → ℂ} {f : GA (frank n) (Fld n) → ℂ} {L : ℂ → ℂ} {z : ℂ}

theorem ne_zero_on_edge (two : 2 ≤ frank n) (c : IsForm S α f) (ne : f ≠ 0) (h : IsPartialLFunction₂ S α L) (e : z.re = (frank n + 1) / 2) : L z ≠ 0 := fun zero => by
  obtain ⟨T, sub, f, c, d, one⟩ := ((eventually_ge_atTop S).and (c.eventually_decays ne)).exists
  have (F : Edge.Mat (frank n) (frank n) (Fld n) → ℂ) := (h.mono sub).isZero (F := F) (s := z) two c (by linarith) (mul_eq_zero_of_left zero _)
  rw [show frank n - conj z = z - 1 from Complex.ext (by simp; linarith) (by simp)] at this
  exact Edge.not_zeros two (isCuspForm_iff.2 ⟨fun e => by simp [e] at one, c.1⟩) ((decays_iff c.left).1 d)
    (T.eventually_cofinite_notMem.mono fun p o => (c.satake p o).1) (fun F b => (this F b).1) fun F b => (this F b).2

theorem ne_zero_on_right (none : IsEmpty (Zeta.Zero n)) (two : 2 ≤ frank n) (c : IsForm S α f) (ne : f ≠ 0) (h : IsPartialLFunction₂ S α L) (l : frank n / 2 < z.re) : L z ≠ 0 := by
  obtain r | r | r := lt_trichotomy z.re ((frank n + 1) / 2)
  exacts [fun e => (h.nonempty_zeroWithTestFunctions two c ne l r e).elim fun t => (t.nonempty_zero two).elim none.false, ne_zero_on_edge two c ne h r, h.ne_zero r]

theorem exists_euler (none : IsEmpty (Zeta.Zero n)) (two : 2 ≤ frank n) (f : Statement.Eigenform (frank n) (Fld n)) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → HasProd (f.factor s) (L s)) ∧ ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0 := by
  have c := isForm_of_eigenform f
  obtain ⟨L, h⟩ := exists_isPartialLFunction two c f.cusp.1 (c.tempered f.cusp.1)
  refine ⟨fun s => L (s + (frank n - 1) / 2), h.entire.comp (by fun_prop), fun s l => ?_, fun s l => ne_zero_on_right none two c f.cusp.1 h (by simp; linarith)⟩
  beta_reduce
  rw [h.eq _ (by simp; linarith), add_sub_cancel_right]
  exact (SteinbergForms.Analysis.Standard.hasProd_euler h.tempered l).congr_fun fun p => by simp only [Statement.Eigenform.factor, Complex.cpow_neg, div_eq_mul_inv]

variable (none : ∀ (n : ℕ) [HasField n], 2 ≤ frank n → IsEmpty (Zeta.Zero n))
include none

theorem riemannHypothesis_of : Statement.RiemannHypothesis := fun E _ _ k two =>
  letI := HasField.of E k (by omega)
  exists_euler (none (k * Module.finrank ℚ E) two) two

end Grand.Cusp
