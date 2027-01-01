import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.f7_71

theorem esymm_big (s : Multiset ℂ) {j : ℕ} (h : s.card < j) : s.esymm j = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

end ArtinGaloisProofs.f7_71
