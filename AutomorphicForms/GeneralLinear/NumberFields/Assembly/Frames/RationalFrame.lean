import GaussianModel.FormsAsCovers.Statement
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import AutomorphicForms.GeneralLinear.Assembly.Statement.RationalField
import AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import GaussianModel.LanglandsGroup.Main
import GaussianModel.FiniteCovers.MainTheoremPart01
import GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.ConverseHypotheses
import GaussianModel.FormsAsCovers.Correspondence.RankinSelberg
import GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.WeilGroup

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link
open LanglandsGroupStatements

variable {n : ℕ}

theorem isCusp_iff {φ : G ℚ n → ℂ} : IsCusp φ ↔ RamanujanBound.Statement.IsCuspForm φ := by
  have e : IsCuspidal φ ↔ RamanujanBound.Statement.IsCuspidal φ := by
    simp only [IsCuspidal, RamanujanBound.Statement.IsCuspidal, Main.SatakeParameterComparison.unipotent_eq]
  exact ⟨fun h => ⟨h.ne, h.cont, h.bdd, h.inv, e.1 h.cusp⟩, fun h => ⟨h.ne_zero, h.continuous, h.bounded, h.left, e.2 h.cuspidal⟩⟩

theorem hasSatake_iff {v : Pl ℚ} {φ : G ℚ n → ℂ} {α : Fin n → ℂ} : HasSatake v φ α ↔ RamanujanBound.Statement.HasSatake v φ α := by
  have e (ϖ : (v.adicCompletion ℚ)ˣ) (j : ℕ) : (RamanujanBound.Statement.heckeMatrix ϖ j : GL (Fin n) _) = blockScalarDiagonal j ϖ := by
    refine Units.ext (congrArg diagonal (funext fun a => ?_))
    exact apply_ite Units.val _ _ _
  refine ⟨fun h => ⟨h.unr, fun ϖ hϖ j h1 hj g => ?_⟩, fun h => ⟨h.unramified, fun ϖ hϖ j h1 hj g => ?_⟩⟩
  · rw [e]; exact h.eig ϖ hϖ j h1 hj g
  · have := h.hecke ϖ hϖ j h1 hj g
    rw [e] at this; exact this

def toRelease (f : Eigenform n) : FormsOfAllRanks.Statement.Eigenform n ℚ :=
  ⟨f.φ, f.S, f.α, isCusp_iff.1 f.cusp, fun v hv => hasSatake_iff.1 (f.sat v hv)⟩

theorem hasShifts {χ : QuaternionForms.WeilReal → ℂ} {μ : Multiset ℂ} (h : FiniteCoverTheory.HasShifts χ μ) : HasShifts χ μ := by
  induction h with
  | one β => exact .one β
  | sign β => exact .sign β
  | induced β h => exact .induced β h
  | zero => exact .zero
  | add _ _ a b => exact .add a b

def completion {α : Nat.Primes → Multiset ℂ} {μ : Multiset ℂ} (c : FiniteCoverTheory.Completion α μ) : Completion α μ :=
  ⟨c.extra, c.norm_extra, c.poles, c.Q, c.Q_pos, c.η, c.norm_η, c.Ξ, c.entire, c.riemann, c.equation, c.hasProd⟩

end GeneralLinearForms.Link
