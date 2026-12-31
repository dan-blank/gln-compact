import ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.Tor
open Gal IsLocalRing Function Polynomial
variable {n : ℕ} {R k B : Type} [CommRing R] [Field k] [Ring B] [Algebra R B] {t : Fin n → R} {l : Fin (n + 1) → R} {y : Mat n R}

def Sep (l : Fin (n + 1) → R) : Prop := Pairwise fun i j => IsUnit (l i - l j)

theorem Sep.surj (h : Sep l) : Surjective (aeval (R := R) l) := fun d => by
  have u : IsUnit (Matrix.vandermonde l) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde]
    exact IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun j m => h (Finset.mem_Ioi.1 m).ne'
  obtain ⟨c, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 u d
  exact ⟨∑ i, c i • X ^ i.1, by ext; simp [Matrix.mulVec, dotProduct, mul_comm]⟩

theorem Sep.lin (h : Sep l) (M : Mat n R) (i) : ∃ c : Mat n R, ∀ Z (d : Fin (n + 1) → R),
    (∀ a : ℕ, (M ^ a * Z).trace = ∑ j, l j ^ a * d j) → (c * Z).trace = d i := by
  obtain ⟨q, e⟩ := h.surj (Pi.single i 1)
  refine ⟨aeval M q, fun Z d H => ?_⟩
  rw [← single_one_dotProduct i d, ← e]
  simp only [aeval_eq_sum_range, Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, H, sum_dotProduct, smul_dotProduct]; rfl

variable {p : ℕ} [hp : Fact p.Prime]

end ArtinAllFields.GaloisLifts.LiftingRing.Tor
