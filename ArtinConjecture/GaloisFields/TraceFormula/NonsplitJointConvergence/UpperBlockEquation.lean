import ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.Vanishing
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

open ArtinGaloisProofs.InertUnramifiedVector (det_deltaUnitriangular)
variable {n r j : ℕ}

theorem pU_apply_eq_zero_of_lt {l : ℕ} (U : Tri l → Q.y.K) (i c : Fin l) (h : c < i) : Q.unipotentQuotientRepresentative U i c = 0 := by
  simp only [QL.unipotentQuotientRepresentative, Matrix.of_apply]
  rw [if_neg (fun e => by subst e; exact lt_irrefl _ h), dif_neg (fun e => lt_asymm e h)]

theorem ul_upperLeftEmbed_apply_eq_zero_of_lt {l : ℕ} (hl : l ≤ r) (U : Tri l → Q.y.K) (i c : Fin n) (h : c.val < i.val) :
    Q.ul n (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U)) i c = 0 := by
  have hne : i ≠ c := fun e => by subst e; omega
  by_cases hi : i.val < r ∧ c.val < r
  · rw [ul_entry_upper_left Q _ i c hi.1 hi.2]; simp only [QL.upperLeftEmbed, Matrix.of_apply]
    by_cases hl' : i.val < l ∧ c.val < l
    · rw [dif_pos hl']; exact pU_apply_eq_zero_of_lt Q U _ _ (by simp only [Fin.lt_def]; omega)
    · rw [dif_neg hl', if_neg (fun e => by have := congrArg Fin.val e; simp only [Fin.val_mk] at this; omega)]
  · simp only [QL.ul, Matrix.of_apply]; rw [dif_neg hi, if_neg hne]

theorem ul_upperLeftEmbed_diag_eq_one {l : ℕ} (U : Tri l → Q.y.K) (i : Fin n) : Q.ul n (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U)) i i = 1 := by
  simp only [QL.ul, QL.upperLeftEmbed, Matrix.of_apply]
  split_ifs <;> simp [QL.unipotentQuotientRepresentative]

theorem det_ul_upperLeftEmbed_eq_one {l : ℕ} (hl : l ≤ r) (U : Tri l → Q.y.K) : (Q.ul n (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U))).det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i c (h : c < i) => ul_upperLeftEmbed_apply_eq_zero_of_lt Q hl U i c h)]
  simp [ul_upperLeftEmbed_diag_eq_one]

end ArtinGaloisProofs.InertOrbitalJointIntegrability
