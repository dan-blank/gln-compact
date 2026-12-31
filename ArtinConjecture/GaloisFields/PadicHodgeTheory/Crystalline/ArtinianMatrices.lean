import ArtinConjecture.GaloisFields.PadicHodgeTheory.Crystalline.TensorDualQuotient

set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge PadicHodge.W PadicHodge.G
open ArtinGalois.DeRhamFamilies (Tri Stable restr)

namespace ArtinGaloisProofs.CrystallineTensorDual
noncomputable section

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {R : Type} [CommRing R] [Algebra (Qp p) R]

def CoordinatewiseContinuousOn (H : Subgroup (Γ p)) (F : Γ p → R) : Prop :=
  ∀ φ : R →ₗ[Qp p] Qp p, ContinuousOn (fun g => φ (F g)) H

theorem co_const (x : R) : CoordinatewiseContinuousOn H fun _ => x := fun _ => continuousOn_const

theorem co_sum {ι : Type} (s : Finset ι) {F : ι → Γ p → R} (h : ∀ i ∈ s, CoordinatewiseContinuousOn H (F i)) : CoordinatewiseContinuousOn H fun g => ∑ i ∈ s, F i g :=
  fun φ => (continuousOn_finsetSum s fun i hi => h i hi φ).congr fun g _ => map_sum φ (fun i => F i g) s

theorem co_mul [Module.Finite (Qp p) R] {F G : Γ p → R} (hF : CoordinatewiseContinuousOn H F) (hG : CoordinatewiseContinuousOn H G) :
    CoordinatewiseContinuousOn H fun g => F g * G g := by
  intro φ
  let b := Module.finBasis (Qp p) R
  refine (continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ =>
    ((hF (b.coord i)).mul (hG (b.coord j))).mul (continuousOn_const (c := φ (b i * b j)))).congr fun g _ => ?_
  show φ (F g * G g) = _
  conv_lhs => rw [← b.sum_repr (F g), ← b.sum_repr (G g)]
  simp only [Finset.sum_mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Module.Basis.coord_apply,
    mul_assoc, Pi.mul_apply]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

section Rep
variable {n : ℕ} {M : Γ p → Matrix (Fin n) (Fin n) R}

theorem rep_mat [Module.Finite (Qp p) R] (h1 : M 1 = 1) (hm : ∀ a ∈ H, ∀ b ∈ H, M (a * b) = M a * M b)
    (hc : ∀ i j, CoordinatewiseContinuousOn H fun g => M g i j) : IsRep H (ofMatrix M) := by
  refine ⟨LinearMap.ext fun v => ?_, fun a ha b hb => LinearMap.ext fun v => ?_, fun φ v => ?_⟩
  · show (M 1).mulVec v = v
    rw [h1, Matrix.one_mulVec]
  · show (M (a * b)).mulVec v = (M a).mulVec ((M b).mulVec v)
    rw [hm a ha b hb, Matrix.mulVec_mulVec]
  · refine (continuousOn_finsetSum Finset.univ fun i _ =>
      (co_sum Finset.univ fun j _ => co_mul (hc i j) (co_const (v j))) (φ ∘ₗ LinearMap.single (Qp p) (fun _ : Fin n => R) i)).congr
        fun g _ => ?_
    show φ ((M g).mulVec v) = _
    conv_lhs => rw [← Finset.univ_sum_single ((M g).mulVec v), map_sum]
    rfl

end Rep
end
end ArtinGaloisProofs.CrystallineTensorDual
