import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
open Matrix Module
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.L
open SymplecticTransfer AdelicSymplecticBasics
section ring
variable {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {n : ℕ}
def wl (lam : Fin n → ℤ) : Fin n ⊕ Fin n → ℤ := Sum.elim lam fun i => -lam i
def qj (n j : ℕ) : Fin n → ℤ := fun i => if (i : ℕ) < j then 1 else 0
theorem maximalParabolicWeight_eq_wl (n j : ℕ) : maximalParabolicWeight n j = wl (qj n j) := by
  funext x; rcases x with i | i <;> simp only [maximalParabolicWeight, wl, qj, Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> simp
def Fil (wt' wt : ι → ℤ) (g : Matrix ι ι A) : Prop := ∀ a b, wt' a < wt b → g a b = 0
theorem Fil.map {B : Type} [CommRing B] {wt' wt : ι → ℤ} {g : Matrix ι ι A} (h : Fil wt' wt g) (f : A →+* B) :
    Fil wt' wt (g.map f) := fun a b e => by simp [h a b e]
theorem Fil.conj {wt' wt : ι → ℤ} {g δ x : Matrix ι ι A} (h : Fil wt' wt g) (h' : Fil wt wt' δ)
    (e : g * δ = 1) (hx : Rad wt x) : Rad wt' (g * x * δ) := fun a a' hle => by
  have : g * x * δ = 1 + g * (x - 1) * δ := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e]; abel
  rw [this, Matrix.add_apply, add_eq_left, mul_apply]
  refine Finset.sum_eq_zero fun b' _ => ?_
  by_cases h1 : wt b' < wt' a'
  · rw [h' _ _ h1, mul_zero]
  rw [mul_apply, Finset.sum_eq_zero, zero_mul]
  intro b _
  by_cases h2 : wt' a < wt b
  · rw [h _ _ h2, zero_mul]
  · rw [Matrix.sub_apply, hx b b' (by omega), sub_self, mul_zero]
theorem Fil.inv {l l' : Fin n → ℤ} {g : Sp n A} (h : Fil (wl l') (wl l) g.val) : Fil (wl l) (wl l') (g⁻¹).val := by
  have e : (g⁻¹).val = fromBlocks g.val.toBlocks₂₂ᵀ (-g.val.toBlocks₁₂ᵀ) (-g.val.toBlocks₂₁ᵀ) g.val.toBlocks₁₁ᵀ := by
    rw [SymplecticGroup.coe_inv]
    conv_lhs => rw [← fromBlocks_toBlocks g.val]
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]
  rw [e]
  rintro (a | a) (b | b) hh <;> simp only [wl, Sum.elim_inl, Sum.elim_inr] at hh
  · exact h (.inr b) (.inr a) (by simp only [wl, Sum.elim_inr]; omega)
  · exact neg_eq_zero.2 (h (.inl b) (.inr a) (by simp only [wl, Sum.elim_inr, Sum.elim_inl]; omega))
  · exact neg_eq_zero.2 (h (.inr b) (.inl a) (by simp only [wl, Sum.elim_inr, Sum.elim_inl]; omega))
  · exact h (.inl b) (.inl a) (by simp only [wl, Sum.elim_inl]; omega)
theorem Fil.conj_iff {l l' : Fin n → ℤ} {g : Sp n A} (h : Fil (wl l') (wl l) g.val) (x : Sp n A) :
    x ∈ unipotentRadicalSp (wl l) A ↔ g * x * g⁻¹ ∈ unipotentRadicalSp (wl l') A := by
  simp only [mem_unipotentRadicalSp]
  refine ⟨fun hx => h.conj h.inv (congrArg Subtype.val (mul_inv_cancel g)) hx, fun hx => ?_⟩
  have := h.inv.conj h (congrArg Subtype.val (inv_mul_cancel g)) hx
  have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
  rw [← e]; exact this
theorem mS_mem_unipotentRadicalSp_iff_rad {l : Fin n → ℤ} {a : GL (Fin n) A} : mS a ∈ unipotentRadicalSp (wl l) A ↔ Rad l a.val := by
  rw [mem_unipotentRadicalSp]
  refine ⟨fun h i j e => by simpa [siegelLevi_val, one_apply] using h (.inl i) (.inl j) e, fun h => ?_⟩
  have h' : Rad l (a⁻¹).val := h.inv (Units.inv_mul a)
  rintro (i | i) (j | j) e
  · simpa [siegelLevi_val, one_apply] using h i j e
  · simp [siegelLevi_val]
  · simp [siegelLevi_val]
  · have := h' j i (by simp only [wl, Sum.elim_inr] at e; omega)
    simp only [siegelLevi_val, fromBlocks_apply₂₂, transpose_apply, this, one_apply, Sum.inr.injEq, eq_comm]
end ring
variable {K : Type} [Field K] {n : ℕ}
theorem ginv {X : Type} [Fintype X] [DecidableEq X] (C : Matrix (Fin n) X K) :
    ∃ G : Matrix X (Fin n) K, C * G * C = C ∧ G * C * G = G := by
  set f := Matrix.toLin' C
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g', hg'⟩ := LinearMap.exists_extend g
  have e : C * LinearMap.toMatrix' g' * C = C := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun hg' ⟨f x, x, rfl⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨f x, x, rfl⟩)
    exact (congrArg f h1).trans h2
  refine ⟨LinearMap.toMatrix' g' * C * LinearMap.toMatrix' g', ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, e]
  · set G := LinearMap.toMatrix' g'
    calc G * C * G * C * (G * C * G) = G * (C * G * C) * (G * C * G) := by simp only [Matrix.mul_assoc]
      _ = G * C * (G * C * G) := by rw [e]
      _ = G * (C * G * C) * G := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e]
theorem adapted {U₁ U₃ : Submodule K (Fin n → K)} (h : U₁ ≤ U₃) : ∃ (a : GL (Fin n) K) (l : Fin n → ℤ),
    Antitone l ∧ (∀ i, l i = 1 ∨ l i = 0 ∨ l i = -1) ∧ (∀ v ∈ U₁, ∀ i, l i < 1 → (a.val *ᵥ v) i = 0) ∧
    (∀ v ∈ U₃, ∀ i, l i < 0 → (a.val *ᵥ v) i = 0) ∧ (∀ i, l i = 1 → (fun k => (a⁻¹).val k i) ∈ U₁) ∧
    ∀ i, 0 ≤ l i → (fun k => (a⁻¹).val k i) ∈ U₃ := by
  classical
  have i0 : LinearIndepOn K id (∅ : Set (Fin n → K)) := linearIndepOn_empty K _
  set s₁ := i0.extend (Set.empty_subset (U₁ : Set (Fin n → K)))
  have i1 : LinearIndepOn K id s₁ := i0.linearIndepOn_extend _
  have b1 : s₁ ⊆ U₁ := i0.extend_subset _
  set s₂ := i1.extend (b1.trans h)
  have i2 : LinearIndepOn K id s₂ := i1.linearIndepOn_extend _
  have b2 : s₂ ⊆ U₃ := i1.extend_subset _
  have c1 : s₁ ⊆ s₂ := i1.subset_extend _
  set B0 := Basis.extend i2
  have c2 := i2.subset_extend (Set.subset_univ s₂)
  set e := B0.indexEquiv (Pi.basisFun K (Fin n))
  set l0 : Fin n → ℤ := fun i => if (e.symm i).1 ∈ s₁ then 1 else if (e.symm i).1 ∈ s₂ then 0 else -1 with hl0
  set σ := Tuple.sort fun i => -l0 i
  set B := (B0.reindex e).reindex σ.symm
  have hB : ∀ i, B i = (e.symm (σ i)).1 := fun i => by simp [B, B0]
  have rp : ∀ (s : Set (Fin n → K)), s ⊆ s₂ → ∀ v ∈ Submodule.span K s, ∀ i, B i ∉ s → B.repr v i = 0 := by
    intro s hs v hv i hi
    have sub : s ⊆ B '' {i | B i ∈ s} := fun x hx =>
      ⟨σ.symm (e ⟨x, c2 (hs hx)⟩), by simp [hB, hx], by simp [hB]⟩
    have : v ∈ Submodule.span K (B '' {i | B i ∈ s}) := Submodule.span_mono sub hv
    exact Finsupp.notMem_support_iff.1 fun hh => hi (B.repr_support_subset_of_mem_span _ this hh)
  let a : GL (Fin n) K := ⟨B.toMatrix (Pi.basisFun K (Fin n)), (Pi.basisFun K (Fin n)).toMatrix B,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have ha : ∀ v i, (a.val *ᵥ v) i = B.repr v i := fun v i => by
    have := congrFun (Basis.toMatrix_mulVec_repr (Pi.basisFun K (Fin n)) B v) i
    have e2 : ⇑((Pi.basisFun K (Fin n)).repr v) = v := funext fun k => by simp
    rw [e2] at this
    exact this
  have ha' : ∀ i, (fun k => (a⁻¹).val k i) = B i := fun i => funext fun k => by
    change (Pi.basisFun K (Fin n)).toMatrix B k i = _
    simp [Basis.toMatrix_apply]
  refine ⟨a, fun i => l0 (σ i), fun i j hij => ?_, fun i => ?_, fun v hv i hi => ?_, fun v hv i hi => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · have := Tuple.monotone_sort (fun i => -l0 i) hij
    simpa using this
  · simp only [hl0]; split_ifs <;> simp
  · rw [ha]
    refine rp s₁ c1 v (i0.subset_span_extend _ hv) i fun hh => ?_
    simp [hl0, ← hB, hh] at hi
  · rw [ha]
    refine rp s₂ le_rfl v (i1.subset_span_extend _ hv) i fun hh => ?_
    simp only [hl0, ← hB, hh] at hi
    split_ifs at hi <;> simp at hi
  · rw [ha']
    simp only [hl0, ← hB] at hi
    by_contra hh
    have : B i ∉ s₁ := fun h1 => hh (b1 h1)
    simp only [this, if_false] at hi
    split_ifs at hi <;> simp at hi
  · rw [ha']
    simp only [hl0, ← hB] at hi
    split_ifs at hi with h1 h2
    exacts [h (b1 h1), b2 h2, by simp at hi]
end EisensteinContinuation.L
