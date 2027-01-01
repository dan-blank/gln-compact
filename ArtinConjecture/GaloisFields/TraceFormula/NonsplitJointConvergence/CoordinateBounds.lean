import ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.Continuity
import ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.CoordinateBounds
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
open ArtinGaloisProofs.WhittakerOfAverage (continuous_unipotentSection₃)
open ArtinGaloisProofs.a5y_conv (eN submatrix_ul_eq_fromBlocks)
variable {n r j : ℕ}

theorem sub_inj (h : r ≤ n) (M N : Matrix (Fin n) (Fin n) Q.x.K)
    (hMN : M.submatrix (eN h) (eN h) = N.submatrix (eN h) (eN h)) : M = N := by
  refine Matrix.ext fun i c => ?_
  have := congrFun (congrFun hMN ((eN h).symm i)) ((eN h).symm c)
  simpa using this

theorem upperLeft_map_mul (h : r ≤ n) (a b : Matrix (Fin r) (Fin r) Q.x.K) : Q.ul n (a * b) = Q.ul n a * Q.ul n b := by
  apply sub_inj Q h
  rw [← Matrix.submatrix_mul_equiv _ _ _ (eN h) _, submatrix_ul_eq_fromBlocks, submatrix_ul_eq_fromBlocks, submatrix_ul_eq_fromBlocks, Matrix.fromBlocks_multiply]
  simp

theorem upperLeft_map_one (h : r ≤ n) : Q.ul n (1 : Matrix (Fin r) (Fin r) Q.x.K) = 1 := by
  apply sub_inj Q h
  rw [submatrix_ul_eq_fromBlocks, Matrix.submatrix_one_equiv, Matrix.fromBlocks_one]

theorem bar_one'' {a : ℕ} : Q.entrywiseConjugate (1 : Matrix (Fin a) (Fin a) Q.x.K) = 1 := by
  simp only [QL.entrywiseConjugate]; exact Matrix.map_one _ (map_zero Q.σ) (map_one Q.σ)

theorem ent_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) Q.x.K) (i : Fin a) (c : Fin b) :
    ‖A i c‖ ≤ ‖∑ i, ∑ c, ‖A i c‖‖ := by
  rw [Real.norm_eq_abs]
  have h1 : ‖A i c‖ ≤ ∑ c, ‖A i c‖ :=
    Finset.single_le_sum (f := fun c => ‖A i c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  have h3 : ∑ c, ‖A i c‖ ≤ ∑ i, ∑ c, ‖A i c‖ :=
    Finset.single_le_sum (f := fun i => ∑ c, ‖A i c‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ _)
  linarith [le_abs_self (∑ i, ∑ c, ‖A i c‖)]

theorem cont_ent {X : Type} [TopologicalSpace X] {a b : ℕ} (f : X → Matrix (Fin a) (Fin b) Q.x.K) (hf : Continuous f) :
    Continuous fun x => ∑ i, ∑ c, ‖f x i c‖ :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun c _ => (hf.matrix_elem i c).norm

theorem box_act {a : ℕ} (c : Matrix (Fin a) (Fin a) Q.x.K) (M : ℝ) : ∃ M' : ℝ, ∀ S : Matrix (Fin a) (Fin a) Q.x.K,
    (∀ i k, ‖S i k‖ ≤ M) → ∀ i k, ‖Q.act S c i k‖ ≤ M' := by
  have hc : Continuous fun S : Matrix (Fin a) (Fin a) Q.x.K => Q.act S c := by
    simp only [QL.act]; exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  obtain ⟨B, hB⟩ := box_bound _ (cont_ent Q _ hc) M
  exact ⟨B, fun S hS i k => (ent_le Q _ i k).trans (hB S hS)⟩

theorem T_eq {l : ℕ} (hl : l ≤ r) (U : Tri l → Q.y.K) (s u : Matrix (Fin n) (Fin n) Q.x.K) (hu : IsUnit u.det) :
    Q.act s u = Q.ul n (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U)) * Q.act s (u * Q.ul n (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U))) *
      Q.entrywiseConjugate (Q.ul n (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U))).adjugate := by
  have hL : IsUnit (Q.ul n (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U))).det := by rw [det_ul_upperLeftEmbed_eq_one Q hl U]; exact isUnit_one
  rw [act_mul, act_eq Q _ _ hL, Matrix.mul_assoc, QL.entrywiseConjugate, QL.entrywiseConjugate, ← Matrix.map_mul, Matrix.mul_adjugate,
    det_ul_upperLeftEmbed_eq_one Q hl U, one_smul]
  rw [show (1 : Matrix (Fin n) (Fin n) Q.x.K).map Q.σ = 1 from bar_one'' Q, Matrix.mul_one]

theorem core (hr1 : 1 ≤ r) (hr : r ≤ n) (h2r : 2 * r ≤ n) (hrj : r ≤ j) (hjn : j < n)
    (PB : ∀ M : ℝ, ∃ B : ℝ, ∀ (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
        (z : Fin r × Fin (n - j - 1) → Q.x.K),
        (∀ a b, ‖Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j X yd yk z) a b‖ ≤ M) →
        (∀ i, ‖X i‖ ≤ B) ∧ (∀ i, ‖yd i‖ ≤ B) ∧ (∀ i, ‖yk i‖ ≤ B) ∧ (∀ i, ‖z i‖ ≤ B))
    (hdet : ∀ X yd yk z, IsUnit (Q.stabiliserQuotientSection n r j X yd yk z).det)
    (g : Matrix (Fin r) (Fin r) Q.x.K) (hg : IsUnit g.det) (M : ℝ) :
    ∃ B : ℝ, ∀ (U : Tri (j + r - n + 1) → Q.y.K) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
      (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K),
      (∀ a b, ‖Q.act (Q.sX n r (Q.eJ n r j))
        (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) * g)) a b‖ ≤ M) →
      (∀ i, ‖U i‖ ≤ B) ∧ (∀ i, ‖X i‖ ≤ B) ∧ (∀ i, ‖yd i‖ ≤ B) ∧ (∀ i, ‖yk i‖ ≤ B) ∧ (∀ i, ‖z i‖ ≤ B) := by
  intros; apply _root_.ArtinGaloisProofs.InertOrbitalIntegrability.jj.core <;> assumption

end ArtinGaloisProofs.InertOrbitalJointIntegrability
