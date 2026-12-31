import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Specialisation

namespace ArtinSoluble.G.TwistRankBound
open Matrix Charts Module

variable {K K' I W l m n : Type} [Field K] [Field K'] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype l] [Fintype m] [Fintype n]

theorem rank_add (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank; rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_of_range {A : Matrix m n K} {B : Matrix m l K} (h : ∀ x, ∃ y, B *ᵥ y = A *ᵥ x) : A.rank ≤ B.rank :=
  Submodule.finrank_mono fun _ ⟨x, e⟩ => e ▸ h x

theorem rank_swap (A B : Matrix m n K) : (A - B).rank ≤ (B - A).rank :=
  rank_of_range fun x => ⟨-x, by rw [mulVec_neg, ← neg_mulVec, neg_sub]⟩

theorem rank_null (A : Matrix m n K) : A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n :=
  A.mulVecLin.finrank_range_add_finrank_ker.trans (by simp)

theorem rank_of_ker {A : Matrix m n K} {B : Matrix l n K} (h : ∀ x, B *ᵥ x = 0 → A *ᵥ x = 0) : A.rank ≤ B.rank := by
  have := Submodule.finrank_mono (s := LinearMap.ker B.mulVecLin) (t := LinearMap.ker A.mulVecLin) h
  have := rank_null A
  have := rank_null B
  omega

theorem range_of_rank {A : Matrix m n K} {B : Matrix m l K} (h : (fromCols A B).rank ≤ A.rank) (x) :
    ∃ y, A *ᵥ y = B *ᵥ x := by
  have : LinearMap.range A.mulVecLin = LinearMap.range (fromCols A B).mulVecLin :=
    Submodule.eq_of_le_of_finrank_le (fun _ ⟨x, e⟩ => ⟨Sum.elim x 0, by simp [← e]⟩) h
  exact this.ge ⟨Sum.elim 0 x, by simp⟩

theorem ker_of_rank {A : Matrix m n K} {B : Matrix l n K} (h : (fromRows A B).rank ≤ A.rank) {x} (hx : A *ᵥ x = 0) :
    B *ᵥ x = 0 := by
  rw [← rank_transpose, ← rank_transpose A, transpose_fromRows] at h
  refine dotProduct_eq_zero _ fun u => ?_
  obtain ⟨y, e⟩ := range_of_rank h u
  rw [mulVec_transpose, mulVec_transpose] at e
  rw [dotProduct_comm, dotProduct_mulVec, ← e, ← dotProduct_mulVec, hx, dotProduct_zero]

section
variable (G H : Matrix (I ⊕ W) (I ⊕ W) K) (t : W → K)

def den : Matrix W W K := 1 + diagonal t * G.toBlocks₂₂

noncomputable def mid : Matrix W W K := (den G t)⁻¹ * diagonal t

noncomputable def sl : Matrix I I K := G.toBlocks₁₁ - G.toBlocks₁₂ * mid G t * G.toBlocks₂₁

theorem one_add_eq : 1 + diagonal (Sum.elim 0 t) * G = fromBlocks 1 0 (diagonal t * G.toBlocks₂₁) (den G t) := by
  ext (a | a) (b | b) <;> simp [den, Matrix.one_apply, toBlocks₂₁, toBlocks₂₂]

theorem ev_eq : ev (pminor G) (Sum.elim 0 t) = (den G t).det := by simp [ev_pminor, one_add_eq]

variable {G H t}

theorem pminor_sl (h : (den G t).det ≠ 0) : pminor (sl G t) = part Sum.inl (slope (pminor G) (Sum.elim 0 t)) := by
  rw [slope_pminor (by rw [ev_eq]; exact h.isUnit), part_pminor_eq_pminor_submatrix Sum.inl_injective, matrixResolventSlope, one_add_eq,
    inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ (by simp [isUnit_iff_isUnit_det, h])]
  congr 1
  nth_rw 2 [← fromBlocks_toBlocks G]
  ext a b
  simp [fromBlocks_multiply, sl, mid, Matrix.mul_assoc, sub_eq_add_neg]

theorem sl_sub (h : (den G t).det ≠ 0) (h' : (den H t).det ≠ 0) : sl G t - sl H t =
    fromCols (1 : Matrix I I K) (-(G.toBlocks₁₂ * mid G t)) *
      ((G - H) * fromRows (1 : Matrix I I K) (-(mid H t * H.toBlocks₂₁))) := by
  have k : mid G t * (G.toBlocks₂₂ - H.toBlocks₂₂) * mid H t = mid H t - mid G t := by
    rw [mid, mul_assoc _ (diagonal t), show diagonal t * (G.toBlocks₂₂ - H.toBlocks₂₂) = den G t - den H t by simp [den, mul_sub],
      mul_sub, nonsing_inv_mul _ h.isUnit, sub_mul, one_mul, mul_assoc, mid, mul_nonsing_inv_cancel_left _ _ h'.isUnit]
  replace k := congrArg (G.toBlocks₁₂ * · * H.toBlocks₂₁) k
  rw [show G - H = fromBlocks (G.toBlocks₁₁ - H.toBlocks₁₁) (G.toBlocks₁₂ - H.toBlocks₁₂) (G.toBlocks₂₁ - H.toBlocks₂₁)
    (G.toBlocks₂₂ - H.toBlocks₂₂) from (fromBlocks_toBlocks _).symm, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp only [sl, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc] at k ⊢
  linear_combination (norm := abel) -k

variable {S : Sp K K'} {G' : Matrix (I ⊕ W) (I ⊕ W) K'} {t' : W → K'}

theorem Sp.M.den (h : S.M G G') (k : ∀ y, S.R (t y) (t' y)) : S.M (den G t) (den G' t') :=
  (Sp.M.diagonal fun _ => .one).add ((Sp.M.diagonal k).mul (h.submatrix .inr .inr))

theorem Sp.M.den_ne (h : S.M G G') (k : ∀ y, S.R (t y) 0) : (TwistRankBound.den G t).det ≠ 0 := (h.den k).det.ne_zero (by simp [TwistRankBound.den])

theorem Sp.M.sl (h : S.M G G') (k : ∀ y, S.R (t y) (t' y)) (n : (TwistRankBound.den G' t').det ≠ 0) : S.M (sl G t) (sl G' t') :=
  (h.submatrix .inl .inl).sub (((h.submatrix .inl .inr).mul (((h.den k).inv n).mul (.diagonal k))).mul (h.submatrix .inr .inl))

end

variable {G : Pair (I ⊕ W) K}

variable (G) in
def Low (t : Bool → W → K) : Prop :=
  (∀ e, (den (G e) (t e)).det ≠ 0) → (diff fun e => sl (G e) (t e)).rank ≤ (diff G).toBlocks₁₁.rank

variable (G) in
def Free : Prop := ∀ x, ∃ v, (diff G).toBlocks₁₁ *ᵥ v = 0 ∧ (G false).toBlocks₂₁ *ᵥ v = x

theorem Free.eq_zero (h : Free fun e => (G e)ᵀ) {x}
    (hx : (G false).toBlocks₁₂ *ᵥ x ∈ LinearMap.range (diff G).toBlocks₁₁.mulVecLin) : x = 0 := by
  refine dotProduct_eq_zero _ fun y => ?_
  obtain ⟨v, h1 : (diff G).toBlocks₁₁ᵀ *ᵥ v = 0, h2 : (G false).toBlocks₁₂ᵀ *ᵥ v = y⟩ := h y
  obtain ⟨z, e⟩ := hx
  rw [← h2, dotProduct_mulVec, vecMul_transpose, ← e, mulVecLin_apply, ← vecMul_transpose, ← dotProduct_mulVec, h1,
    dotProduct_zero]

variable [Uncountable K]

theorem deriv {t : Bool → W → K} (h : ∀ x : K, Low G (x • t)) {v} (hv : (diff G).toBlocks₁₁ *ᵥ v = 0) :
    (diff fun e => (G e).toBlocks₁₂ * diagonal (t e) * (G e).toBlocks₂₁) *ᵥ v ∈
      LinearMap.range (diff G).toBlocks₁₁.mulVecLin := by
  obtain ⟨x, S, hx, x0, hS⟩ := Sp.exists_small (Sum.elim (ents G) (Sum.elim t.uncurry v))
  have sG : ∀ e, S.M (G e) (G e) := fun e a b => hS (.inl (e, a, b))
  have st : ∀ e y, S.R (t e y) (t e y) := fun e y => hS (.inr (.inl (e, y)))
  have s0 : ∀ e y, S.R ((x • t e) y) 0 := fun e y => by simpa using x0.mul (st e y)
  let E (e) := (G e).toBlocks₁₂ * ((den (G e) (x • t e))⁻¹ * diagonal (t e)) * (G e).toBlocks₂₁
  set E₀ := fun e => (G e).toBlocks₁₂ * diagonal (t e) * (G e).toBlocks₂₁
  have sE : ∀ e, S.M (E e) (E₀ e) := fun e => (((sG e).submatrix .inl .inr).mul (by
    simpa [den] using (((sG e).den (s0 e)).inv (by simp [den])).mul (.diagonal (st e)))).mul ((sG e).submatrix .inr .inl)
  have r := h x fun e => (sG e).den_ne (s0 e)
  rw [show (diff fun e => sl (G e) ((x • t) e)) = (diff G).toBlocks₁₁ - x • diff E by
    change _ = (G false).toBlocks₁₁ - (G true).toBlocks₁₁ - _
    simp only [diff, sl, mid, E, Pi.smul_apply, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]; module] at r
  have s : S.M (fromCols ((diff G).toBlocks₁₁ - x • diff E) (diff E * replicateCol Unit v))
      (fromCols (diff G).toBlocks₁₁ (diff E₀ * replicateCol Unit v)) := by
    rintro a (b | b)
    · have := ((sG false).sub (sG true) (.inl a) (.inl b)).sub (x0.mul ((sE false).sub (sE true) a b))
      rwa [zero_mul, sub_zero] at this
    · exact ((sE false).sub (sE true)).mul (H := replicateCol Unit v) (H' := replicateCol Unit v)
        (fun i _ => hS (.inr (.inr i))) a b
  have c : ∀ z : Unit → K, replicateCol Unit v *ᵥ z = z () • v := fun z => by ext; simp [mulVec, mul_comm]
  have := range_of_rank (s.rank_le.trans ((rank_of_range fun z => ⟨z ∘ .inl - (z (.inr ()) / x) • v, by
    rw [fromCols_mulVec, ← mulVec_mulVec, c, mulVec_sub, mulVec_smul, sub_mulVec _ _ v, hv, smul_mulVec]
    simp [smul_smul, hx, mulVec_smul]⟩).trans r)) 1
  rwa [← mulVec_mulVec, c, Pi.one_apply, one_smul] at this

theorem eq_of_low {t : Bool → W → K} (h : ∀ x : K, Low G (x • t)) (f : Free G) (f' : Free fun e => (G e)ᵀ)
    (r : (diff G).rank ≤ (diff G).toBlocks₁₁.rank) : t false = t true := by
  obtain ⟨v, hv, e⟩ := f 1
  have h1 : ((G false).toBlocks₂₁ - (G true).toBlocks₂₁) *ᵥ v = 0 := ker_of_rank (by
    refine (congrArg Matrix.rank ?_).trans_le ((rank_submatrix_le _ id Sum.inl).trans r); ext (a | a) b <;> rfl) hv
  have h2 : ((G false).toBlocks₁₂ - (G true).toBlocks₁₂) *ᵥ t true ∈ LinearMap.range (diff G).toBlocks₁₁.mulVecLin :=
    range_of_rank (A := (diff G).toBlocks₁₁) (by refine (congrArg Matrix.rank ?_).trans_le ((rank_submatrix_le _ Sum.inl id).trans r); ext a (b | b) <;> rfl) _
  rw [sub_mulVec, sub_eq_zero, e] at h1
  refine sub_eq_zero.1 (f'.eq_zero ?_)
  convert sub_mem (deriv h hv) h2 using 1
  have : ∀ e, diagonal (t e) *ᵥ 1 = t e := fun e => by ext; simp [mulVec_diagonal]
  simp only [diff, sub_mulVec, ← mulVec_mulVec, e, ← h1, this, mulVec_sub]; abel

end ArtinSoluble.G.TwistRankBound
