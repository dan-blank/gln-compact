import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs

namespace ArtinSoluble.Charts
open Matrix Function
open scoped symmDiff

variable {ι κ R S : Type} [CommRing R] [CommRing S] [DecidableEq ι]

@[simp] lemma chartCoordinate_empty : sel (∅ : Finset ι) = Sum.inl := by ext i; simp [sel]
@[simp] lemma complementCoordinate_empty : complementCoordinate (∅ : Finset ι) = Sum.inr := by ext i; simp [complementCoordinate]

lemma chartCoordinate_or_complementCoordinate (J : Finset ι) (k : ι ⊕ ι) : (∃ i, sel J i = k) ∨ ∃ i, complementCoordinate J i = k := by
  rcases k with i | i <;> by_cases h : i ∈ J
  · exact .inr ⟨i, if_pos h⟩
  · exact .inl ⟨i, if_neg h⟩
  · exact .inl ⟨i, if_pos h⟩
  · exact .inr ⟨i, if_neg h⟩

lemma ext_chartCoordinate {X : Type} (J : Finset ι) {v v' : ι ⊕ ι → X} (h : v ∘ sel J = v' ∘ sel J)
    (h' : v ∘ complementCoordinate J = v' ∘ complementCoordinate J) : v = v' := by
  ext k
  rcases chartCoordinate_or_complementCoordinate J k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [congrFun h i, congrFun h' i]

lemma chartCoordinate_symmDiff (J I : Finset ι) (i : ι) :
    sel (J ∆ I) i = if i ∈ I then complementCoordinate J i else sel J i := by
  by_cases h : i ∈ J <;> by_cases h' : i ∈ I <;> simp [sel, complementCoordinate, Finset.mem_symmDiff, h, h']

@[simp] lemma frame_chartCoordinate (J : Finset ι) (A : Matrix ι ι R) (i j : ι) :
    frame J A (sel J i) j = (1 : Matrix ι ι R) i j := by
  by_cases h : i ∈ J <;> simp [frame, sel, h]

@[simp] lemma frame_complementCoordinate (J : Finset ι) (A : Matrix ι ι R) (i j : ι) :
    frame J A (complementCoordinate J i) j = A i j := by
  by_cases h : i ∈ J <;> simp [frame, complementCoordinate, h]

@[simp] lemma frame_empty_inl (A : Matrix ι ι R) (i j : ι) :
    frame ∅ A (.inl i) j = (1 : Matrix ι ι R) i j := by simp [frame]

@[simp] lemma frame_empty_inr (A : Matrix ι ι R) (i j : ι) : frame ∅ A (.inr i) j = A i j := by
  simp [frame]

@[simp] lemma frame_submatrix_chartCoordinate (J : Finset ι) (A : Matrix ι ι R) :
    (frame J A).submatrix (sel J) id = 1 := by ext; simp

@[simp] lemma frame_submatrix_complementCoordinate (J : Finset ι) (A : Matrix ι ι R) :
    (frame J A).submatrix (complementCoordinate J) id = A := by ext; simp

@[simp] lemma pminor_empty (A : Matrix ι ι R) : pminor A ∅ = 1 := by simp [pminor]

lemma principalMinor_eq_det_submatrix {n : Type} [Fintype n] [DecidableEq n] (A : Matrix ι ι R) {J : Finset ι}
    (e : n → ι) (he : Injective e) (hJ : ∀ i, i ∈ J ↔ ∃ k, e k = i) :
    pminor A J = (A.submatrix e e).det := by
  let E : n ≃ J := Equiv.ofBijective (fun k => ⟨e k, (hJ _).2 ⟨k, rfl⟩⟩)
    ⟨fun a b h => he (congrArg Subtype.val h), fun i => ((hJ i).1 i.2).imp fun _ => Subtype.ext⟩
  exact (det_submatrix_equiv_self E _).symm

@[simp] lemma principalMinor_singleton (A : Matrix ι ι R) (i : ι) : pminor A {i} = A i i := by
  simp [pminor]

lemma cols_comp (f : R →+* S) (w : (ι → κ) → R) (a : ι → κ) :
    cols (f ∘ w) a = (cols w a).map f := rfl

variable [Fintype ι]

lemma mem_graph {J : Finset ι} {A : Matrix ι ι R} {v : ι ⊕ ι → R} :
    v ∈ graph J A ↔ v ∘ complementCoordinate J = A *ᵥ (v ∘ sel J) := Iff.rfl

lemma mem_graph' {J : Finset ι} {A : Matrix ι ι R} {v : ι ⊕ ι → R} :
    v ∈ graph J A ↔ ∀ i, v (complementCoordinate J i) = ∑ j, A i j * v (sel J j) := funext_iff

@[simp] lemma frame_mulVec_comp_chartCoordinate (J : Finset ι) (A : Matrix ι ι R) (x : ι → R) :
    (frame J A *ᵥ x) ∘ sel J = x := by
  change (frame J A).submatrix (sel J) id *ᵥ x = x
  simp

@[simp] lemma frame_mulVec_complementCoordinate (J : Finset ι) (A : Matrix ι ι R) (x : ι → R) :
    (frame J A *ᵥ x) ∘ complementCoordinate J = A *ᵥ x := by
  change (frame J A).submatrix (complementCoordinate J) id *ᵥ x = _
  simp

lemma frame_mulVec_mem (J : Finset ι) (A : Matrix ι ι R) (x : ι → R) :
    frame J A *ᵥ x ∈ graph J A := by simp [mem_graph]

lemma eq_frame_mulVec {J : Finset ι} {A : Matrix ι ι R} {v : ι ⊕ ι → R} (h : v ∈ graph J A) :
    v = frame J A *ᵥ (v ∘ sel J) := ext_chartCoordinate J (by simp) (by rw [frame_mulVec_complementCoordinate]; exact h)

lemma colSpan_frame (J : Finset ι) (A : Matrix ι ι R) : colSpan (frame J A) = graph J A := by
  ext v
  exact ⟨by rintro ⟨x, rfl⟩; exact frame_mulVec_mem J A x, fun h => ⟨_, (eq_frame_mulVec h).symm⟩⟩

lemma pluckerVector₂_map (f : R →+* S) (M : Matrix κ ι R) : pluckerVector₂ (M.map f) = f ∘ pluckerVector₂ M :=
  funext fun _ => (f.map_det _).symm

@[simp] lemma pluckerVector₂_frame_self (J : Finset ι) (A : Matrix ι ι R) : pluckerVector₂ (frame J A) (sel J) = 1 := by
  simp [pluckerVector₂]

lemma pluckerVector₂_frame_symmDiff (J I : Finset ι) (A : Matrix ι ι R) :
    pluckerVector₂ (frame J A) (sel (J ∆ I)) = pminor A I := by
  unfold pluckerVector₂
  rw [← det_submatrix_equiv_self (Equiv.sumCompl (· ∈ I))]
  have : ((frame J A).submatrix (sel (J ∆ I)) id).submatrix (Equiv.sumCompl (· ∈ I))
      (Equiv.sumCompl (· ∈ I)) = fromBlocks (A.submatrix Subtype.val Subtype.val)
      (A.submatrix Subtype.val Subtype.val) 0 1 := by
    ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) <;> simp [chartCoordinate_symmDiff, hi, Matrix.one_apply]
    rintro rfl; contradiction
  rw [this, det_fromBlocks_zero₂₁, det_one, mul_one]; rfl

lemma cols_pluckerVector₂ (M : Matrix κ ι R) (a : ι → κ) :
    cols (pluckerVector₂ M) a = M * (M.submatrix a id).adjugate := by
  ext k j
  have : M.submatrix (update a j k) id = (M.submatrix a id).updateRow j (M k) := by
    ext i l; by_cases h : i = j <;> simp [h]
  change (M.submatrix (update a j k) id).det = _
  rw [this, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    mulVec_transpose]
  rfl

@[simp] lemma cols_pluckerVector₂_frame (J : Finset ι) (A : Matrix ι ι R) :
    cols (pluckerVector₂ (frame J A)) (sel J) = frame J A := by simp [cols_pluckerVector₂]

variable {w : (ι → κ) → R}

lemma IsPluckerVector.map (h : IsPluckerVector w) (f : R →+* S) : IsPluckerVector (f ∘ w) where
  alt a i j hij := by simp [h.alt a i j hij]
  rel a b := by simpa [cols_comp, pluckerVector₂_map] using congrArg f (h.rel a b)

variable {w : (ι → ι ⊕ ι) → R} {J : Finset ι}

end ArtinSoluble.Charts
