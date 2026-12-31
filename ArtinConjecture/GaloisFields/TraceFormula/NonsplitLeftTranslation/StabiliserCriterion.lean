import ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Iteration
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

theorem sig_delta : Q.σ Q.δv = -Q.δv := by
  unfold QL.δv
  rw [Q.ext, G.δσ, map_neg]

theorem barM_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A + B) = Q.entrywiseConjugate A + Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate]

theorem barM_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A - B) = Q.entrywiseConjugate A - Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate]

theorem barM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.mul_apply]

theorem barM_smul {n : ℕ} (c : Q.x.K) (A : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (c • A) = Q.σ c • Q.entrywiseConjugate A := by
  ext i j; simp [QL.entrywiseConjugate]

theorem barM_one {n : ℕ} : Q.entrywiseConjugate (1 : Matrix (Fin n) (Fin n) Q.x.K) = 1 := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.one_apply]

theorem act_fix {n : ℕ} (g E : Matrix (Fin n) (Fin n) Q.x.K) (hg : Q.entrywiseConjugate g = g) (hE : Q.entrywiseConjugate E = E)
    (hEE : E * E = 0) (hu : IsUnit (g + Q.δv • (E * g - g * E)).det) :
    Q.act (1 + (2 * Q.δv) • E) (g + Q.δv • (E * g - g * E)) = 1 + (2 * Q.δv) • E := by
  unfold QL.act
  have hb : Q.entrywiseConjugate (g + Q.δv • (E * g - g * E)) = g - Q.δv • (E * g - g * E) := by
    rw [barM_add, barM_smul, barM_sub, barM_mul, barM_mul, hg, hE, sig_delta, neg_smul, ← sub_eq_add_neg]
  have key : (1 + (2 * Q.δv) • E) * (g - Q.δv • (E * g - g * E)) =
      (g + Q.δv • (E * g - g * E)) * (1 + (2 * Q.δv) • E) := by
    have h3 : E * (E * g) = 0 := by rw [← Matrix.mul_assoc, hEE, Matrix.zero_mul]
    have h4 : g * E * E = 0 := by rw [Matrix.mul_assoc, hEE, Matrix.mul_zero]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul, h3, h4, smul_zero, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E g E]
    module
  rw [Matrix.mul_assoc, hb, key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

def LowerBlock (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if h : r ≤ i.val ∧ j.val < r then Q.e.f (X ⟨i.val - r, by omega⟩ ⟨j.val, h.2⟩) else 0

theorem sX_eq_one_add_smul_lowerBlock (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Q.sX n r X = 1 + (2 * Q.δv) • LowerBlock Q n r X := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.sX, LowerBlock, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; split_ifs with h1 <;> first | (exfalso; omega) | simp
  · simp only [h, if_false, zero_add]; split_ifs <;> ring

theorem lowerBlock_sq (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : LowerBlock Q n r X * LowerBlock Q n r X = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LowerBlock, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem fixF (a : Q.y.K) : Q.σ (Q.e.f a) = Q.e.f a := (Q.fix _).2 ⟨a, rfl⟩

theorem lowerBlock_bar (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Q.entrywiseConjugate (LowerBlock Q n r X) = LowerBlock Q n r X := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.entrywiseConjugate, Matrix.map_apply, LowerBlock, of_apply]
  split_ifs <;> simp [fixF]

theorem act_act {n : ℕ} (s g h : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.act s g) h = Q.act s (g * h) := by
  unfold QL.act
  rw [barM_mul, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

def zc (r l : ℕ) (c : Fin l → Q.y.K) : Fin r → Q.x.K := fun i =>
  if h : i.val < l then Q.e.f (c ⟨i.val, h⟩) else 0

def PartialColumnMatrix (n j l : ℕ) (c : Fin l → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i k =>
  if h : k.val = j ∧ i.val < l then Q.e.f (c ⟨i.val, h.2⟩) else 0

theorem nCol_zc_eq_one_add_partialColumnMatrix {n r j l : ℕ} (hlr : l < r) (hrj : r ≤ j) (c : Fin l → Q.y.K) :
    Q.nCol n r j (zc Q r l c) = 1 + PartialColumnMatrix Q n j l c := by
  refine Matrix.ext fun i k => ?_
  simp only [QL.nCol, zc, PartialColumnMatrix, of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : i = k
  · subst h; split_ifs <;> first | (exfalso; omega) | simp
  · simp only [h, if_false, zero_add]; split_ifs <;> first | (exfalso; omega) | rfl

section stab
variable {n r j l : ℕ}

theorem partialColumnMatrix_mul_self (hlr : l < r) (hrj : r ≤ j) (c : Fin l → Q.y.K) : PartialColumnMatrix Q n j l c * PartialColumnMatrix Q n j l c = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [PartialColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

end stab

end ArtinGaloisProofs.LeftColumnCoordinates
