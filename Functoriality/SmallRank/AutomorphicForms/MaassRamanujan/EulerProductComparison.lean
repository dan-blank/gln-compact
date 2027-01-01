import Mathlib
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.NonsplitPlaces
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.RamanujanFromBaseChange
section
open Filter Topology
noncomputable section
namespace AutomorphicTensorProduct
theorem inv_le_exp {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have h := Real.add_one_le_exp (2 * x)
  have p : 0 < 1 - x := by linarith
  refine le_trans ?_ h
  rw [inv_le_iff_one_le_mul₀ p]
  nlinarith
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem ms1 (α : Fin 1 → ℂ) : ms α = {α 0} := by
  simp [ms]
theorem qx (v : Pl k) {s : ℝ} (hs : 1 < s) : ∃ x : ℝ, ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-(s : ℂ)) = (x : ℂ) ∧ 0 < x ∧ x * SymplecticTransfer.qv v < 1 := by
  have q1 := one_lt_q v
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
  refine ⟨(SymplecticTransfer.qv v : ℝ) ^ (-s), ?_, by positivity, ?_⟩
  · rw [Complex.ofReal_cpow q0.le]; push_cast; rfl
  · have : (SymplecticTransfer.qv v : ℝ) ^ (-s) * SymplecticTransfer.qv v = (SymplecticTransfer.qv v : ℝ) ^ (-s + 1) := by rw [Real.rpow_add_one q0.ne']
    rw [this]
    exact Real.rpow_lt_one_of_one_lt_of_neg q1 (by linarith)
theorem one_hecke (G : BaseChangeAndInduction.Glob) [Fact CharCusp] (v : Pl k) : HeckeM ((Hecke.one k).cusp.loc v) fun _ => 1 := by
  obtain ⟨s, e⟩ := one_sat G v
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -⟩ := G k 1 (Hecke.one k).cusp v one_pos
  obtain ⟨α, hα, ea⟩ := (hs s).1
  rw [e, ms1] at ea
  have : α = fun _ => 1 := funext fun i => by
    rw [Subsingleton.elim i 0]; exact (Multiset.singleton_inj.1 ea).symm
  exact this ▸ hα
end AutomorphicTensorProduct
end
end
noncomputable section
namespace AutomorphicTensorProduct
theorem pow (T : TensorMaassType) (P : ExistsTemperedSplitPlace) (I : In) (F : Fl) : Pow := pow_of T P I F
end AutomorphicTensorProduct
end
