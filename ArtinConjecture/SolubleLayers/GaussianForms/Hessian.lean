import ArtinConjecture.SolubleLayers.GaussianForms.GrassmannianForms
namespace ArtinSoluble.Lin
open Matrix Polynomial
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Infinite K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def der (x : m → K) (y : n → K) (g : Matrix m n K → K) (w : Matrix m n K) : K := g (w + vecMulVec x y) - g w

def HessEq (g : Matrix m n K → K) : Prop := ∀ w, g w ≠ 0 → ∀ x₁ x₂ y₁ y₂,
  g w * der x₁ y₂ (der x₂ y₁ g) w - der x₁ y₂ g w * der x₂ y₁ g w = -(der x₁ y₁ g w * der x₂ y₂ g w)

theorem two_eq (x₁ x₂ : m → K) (y₁ y₂ : n → K) (a b c d : K) :
    (of ![x₁, x₂])ᵀ * !![a, b; c, d] * of ![y₁, y₂] =
      a • vecMulVec x₁ y₁ + b • vecMulVec x₁ y₂ + c • vecMulVec x₂ y₁ + d • vecMulVec x₂ y₂ := by
  ext i j; simp [Matrix.mul_apply, vecMulVec_apply]; ring

theorem hessEq_det (k : K) (G : Matrix n m K) : HessEq fun w : Matrix m n K => k * (1 + w * G).det := by
  intro w hw x₁ x₂ y₁ y₂
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) K, ∀ M : Matrix (Fin 2) (Fin 2) K,
      (1 + (w + (of ![x₁, x₂])ᵀ * M * of ![y₁, y₂]) * G).det = (1 + w * G).det * (1 + M * N).det :=
    ⟨of ![y₁, y₂] * G * (1 + w * G)⁻¹ * (of ![x₁, x₂])ᵀ, fun M => by
      simp only [Matrix.add_mul, ← add_assoc, Matrix.mul_assoc]
      rw [det_add_mul _ _ (right_ne_zero_of_mul hw).isUnit]; simp only [Matrix.mul_assoc]⟩
  have h1 := hN !![0,1;1,0]; have h2 := hN !![1,0;0,0]; have h3 := hN !![0,1;0,0]
  have h4 := hN !![0,0;1,0]; have h5 := hN !![0,0;0,1]
  simp only [two_eq, zero_smul, one_smul, add_zero, ← add_assoc] at h1 h2 h3 h4 h5
  simp only [der, h1, h2, h3, h4, h5, det_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp; ring

theorem HessEq.unique {f g : Matrix m n K → K} (hf : IsForm f) (hg : IsForm g) (ef : HessEq f) (eg : HessEq g)
    (h0 : g 0 ≠ 0) (e0 : f 0 = g 0) (e1 : ∀ i j, f (single i j 1) = g (single i j 1)) (w) : f w = g w := by
  have sg : ∀ (i : m) (j : n), vecMulVec (Pi.single i (1 : K)) (Pi.single j 1) = single i j 1 :=
    fun i j => (single_eq_single_vecMulVec_single i j).symm
  suffices ∀ (S : Finset (m × n)) (w : Matrix m n K), (∀ i j, (i, j) ∉ S → w i j = 0) →
    f w = g w ∧ ∀ i j, f (w + single i j 1) = g (w + single i j 1) from (this .univ w (by simp)).1
  intro S
  induction S using Finset.induction with
  | empty => intro w hw; obtain rfl : w = 0 := (by ext i j; exact hw i j (by simp)); simpa using ⟨e0, e1⟩
  | insert a S ha ih =>
    obtain ⟨k, l⟩ := a
    intro w hw
    obtain ⟨v, t, hv, rfl⟩ : ∃ (v : Matrix m n K) (t : K), (∀ i j, (i, j) ∉ S → v i j = 0) ∧ w = v + t • single k l 1 := by
      refine ⟨w - w k l • single k l 1, w k l, fun i j h => ?_, by abel⟩
      by_cases e : k = i ∧ l = j
      · simp [e.1, e.2]
      · simpa [Matrix.single_apply, e] using hw i j (by grind)
    have two : ∀ i j, f (v + single i j 1 + single k l 1) = g (v + single i j 1 + single k l 1) := by
      intro i j
      obtain ⟨P, hP⟩ := hf.line (single i j 1 + single k l 1) v
      obtain ⟨Q, hQ⟩ := hg.line (single i j 1 + single k l 1) v
      obtain ⟨R, hR⟩ := hg.line 0 v
      have : P = Q := poly_eq (f := R) (fun h => h0 (by simpa [h] using (hR 0).symm)) fun x hx => by
        rw [hR, zero_add] at hx
        obtain ⟨i0, i1⟩ := ih (x • v) fun i j h => by simp [hv i j h]
        have p := ef _ (i0 ▸ hx) (Pi.single i 1) (Pi.single k 1) (Pi.single l 1) (Pi.single j 1)
        have q := eg _ hx (Pi.single i 1) (Pi.single k 1) (Pi.single l 1) (Pi.single j 1)
        simp only [der, sg, i0, i1] at p q
        rw [hP, hQ, add_comm _ (x • v), ← add_assoc]
        exact mul_left_cancel₀ hx (by linear_combination p - q)
      have := congrArg (eval 1) this
      rwa [hP, hQ, one_smul, add_comm _ v, ← add_assoc] at this
    have af := fun w => hf.affine w (Pi.single k 1) (Pi.single l 1) t
    have ag := fun w => hg.affine w (Pi.single k 1) (Pi.single l 1) t
    rw [sg] at af ag
    obtain ⟨i0, i1⟩ := ih v hv
    exact ⟨by rw [af, ag, i0, i1], fun i j => by rw [add_right_comm, af, ag, i1, two]⟩

theorem HessEq.decomposable {g : Matrix m n K → K} (eg : HessEq g) (hg : IsForm g) (h0 : g 0 ≠ 0) :
    ∃ G : Matrix n m K, ∀ w, g w = g 0 * (1 + w * G).det := by
  refine ⟨of fun j i => g (single i j 1) / g 0 - 1, fun w =>
    (HessEq.unique (IsForm.det _ _) hg (hessEq_det _ _) eg h0 (by simp) (fun i j => ?_) w).symm⟩
  have : ∀ G : Matrix n m K, (1 + single i j (1 : K) * G).det = 1 + G j i := fun G => by
    rw [single_eq_single_vecMulVec_single, vecMulVec_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp
  rw [this, of_apply]; field_simp; ring

end ArtinSoluble.Lin
