import ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.ProductInvariance
import ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Set IsDedekindDomain MeasureTheory
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.SmoothL2Approximation
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey ArtinGaloisProofs.EigenfunctionModule₂

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem eq_zero_of_le_inv {a : ℝ} (h0 : 0 ≤ a) (h : ∀ n : ℕ, a ≤ 1 / ((n : ℝ) + 1)) : a = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne h0 (Ne.symm hne))
  linarith [h n]

variable [IsTotallyComplex k]

theorem fst_of_Ac (x : RamanujanSelberg.G k r) (h : ArchimedeanCoordinates x = archTupleOne k r) (i j : Fin r) : (x.val i j).1 = if i = j then 1 else 0 := by
  refine funext fun w => (eC w).injective ?_
  have := congrFun (congrFun (congrFun h w) i) j
  simp only [ArchimedeanCoordinates, archTupleOne] at this
  rw [this]
  split_ifs <;> simp [inf_one, inf_zero]

end ArtinGaloisProofs.SmoothL2Approximation
