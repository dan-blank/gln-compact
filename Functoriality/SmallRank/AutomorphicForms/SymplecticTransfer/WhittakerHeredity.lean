import Functoriality.SmallRank.PadicGroups.SymplecticModels.LeviGelfandKazhdan
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.BlockEmbeddings
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.Statement
import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.PadicGroups.Exponents.Symplectic
section
open NumberField Matrix Function
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer G1 G2 G4
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {lam lam' : Fin n → ℤ} {γ : ℤ → ℤ} {c : ℤ}
  {p : Sp n (Fv F v)}
theorem mem_positiveWeightValues : c ∈ positiveWeightValues lam ↔ (∃ a, lam a = c) ∧ 0 < c := by simp [positiveWeightValues]
def sb (lam : Fin n → ℤ) (c : ℤ) (p : Sp n (Fv F v)) : Matrix (Blk lam c) (Blk lam c) (Fv F v) :=
  p.val.submatrix (fun i => .inl i.1) fun i => .inl i.1
theorem lev_blk (h : ∀ a, 0 ≤ lam a) (hc : 0 < c) : Lev lam c fun i : Blk lam c => Sum.inl i.1 :=
  ⟨fun _ _ e => Subtype.ext (Sum.inl_injective e), fun a => by
    rcases a with a | a
    · simp [wtL]
    · have := h a; simp [wtL]; omega⟩
theorem blkAb_eq (h : ∀ a, 0 ≤ lam a) (hc : 0 < c) : blkAb v lam c p = ‖(sb lam c p).det‖ := by
  let e : Blk lam c ≃ {a // wtL lam a = c} := Equiv.ofBijective (fun i => ⟨.inl i.1, i.2⟩)
    ⟨fun _ _ e => Subtype.ext (Sum.inl_injective (congrArg (·.1) e)), fun a => by
      obtain ⟨i, e⟩ := ((lev_blk h hc).2 a.1).1 a.2
      exact ⟨i, Subtype.ext e⟩⟩
  rw [blkAb, ← det_submatrix_equiv_self e]; rfl
structure Ref (lam lam' : Fin n → ℤ) (γ : ℤ → ℤ) : Prop where
  p' : ∀ a, 0 ≤ lam' a
  m : Monotone γ
  z : γ 0 = 0
  e : ∀ a, lam a = γ (lam' a)
namespace Ref
variable (R : Ref lam lam' γ)
include R
theorem nn (a) : 0 ≤ lam a := by rw [R.e, ← R.z]; exact R.m (R.p' a)
theorem pos (h : 0 < γ c) : 0 < c := lt_of_not_ge fun e => by have := R.m e; rw [R.z] at this; omega
theorem wt {a b} (h : wtL lam' a ≤ wtL lam' b) : wtL lam a ≤ wtL lam b := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [wtL, Sum.elim_inl, Sum.elim_inr] at h ⊢
  · rw [R.e, R.e]; exact R.m h
  · have := R.p' a; have := R.p' b
    rw [R.e, R.e, show lam' a = 0 by omega, show lam' b = 0 by omega, R.z]; rfl
  · have := R.nn a; have := R.nn b; omega
  · rw [R.e, R.e]; exact neg_le_neg (R.m (neg_le_neg_iff.1 h))
theorem par : parabolicSp v lam' ≤ parabolicSp v lam := fun _ h => mem_parabolicSp.2 fun a b e =>
  mem_parabolicSp.1 h a b (lt_of_not_ge fun c => e.not_ge (R.wt c))
theorem lev : leviSp v lam' ≤ leviSp v lam := fun _ h => mem_leviSp.2 fun a b e =>
  mem_leviSp.1 h a b fun c => e ((R.wt c.le).antisymm (R.wt c.ge))
theorem det (hc : 0 < c) (hp : p ∈ parabolicSp v lam') :
    blkAb v lam c p = ∏ c' ∈ (positiveWeightValues lam').filter (γ · = c), blkAb v lam' c' p := by
  have : (sb lam c p).BlockTriangular fun i => -lam' i.1 := fun i j h =>
    mem_parabolicSp.1 hp _ _ (neg_lt_neg_iff.1 h)
  rw [blkAb_eq R.nn hc, this.det, norm_prod]
  symm
  refine Finset.prod_nbij' Neg.neg Neg.neg (fun x hx => ?_) (fun x hx => ?_) (by simp) (by simp) fun x hx => ?_
  · obtain ⟨hx, e⟩ := Finset.mem_filter.1 hx
    obtain ⟨⟨a, rfl⟩, -⟩ := mem_positiveWeightValues.1 hx
    exact Finset.mem_image.2 ⟨⟨a, (R.e a).trans e⟩, Finset.mem_univ _, rfl⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    have := (R.e a.1).symm.trans a.2
    rw [neg_neg]
    exact Finset.mem_filter.2 ⟨mem_positiveWeightValues.2 ⟨⟨_, rfl⟩, R.pos (hc.trans_eq this.symm)⟩, this⟩
  · obtain ⟨hx, e⟩ := Finset.mem_filter.1 hx
    let f : Blk lam' x ≃ {i : Blk lam c // -lam' i.1 = -x} :=
      ⟨fun a => ⟨⟨a.1, by rw [R.e, a.2, e]⟩, congrArg _ a.2⟩, fun a => ⟨a.1.1, neg_injective a.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [blkAb_eq R.p' (mem_positiveWeightValues.1 hx).2, ← det_submatrix_equiv_self f]; rfl
theorem prod (hp : p ∈ parabolicSp v lam') (s : ℤ → ℝ) : ∏ c ∈ positiveWeightValues lam, blkAb v lam c p ^ s c =
    ∏ c ∈ positiveWeightValues lam', blkAb v lam' c p ^ if 0 < γ c then s (γ c) else 0 := by
  rw [Finset.prod_congr (s₁ := positiveWeightValues lam') (g := fun c => if 0 < γ c then blkAb v lam' c p ^ s (γ c) else 1) rfl
    fun c _ => by split_ifs <;> simp, ← Finset.prod_filter,
    ← Finset.prod_fiberwise_of_maps_to (s := (positiveWeightValues lam').filter (0 < γ ·)) (t := positiveWeightValues lam) (g := γ) fun x hx => ?_]
  · refine Finset.prod_congr rfl fun c hc => ?_
    rw [R.det (mem_positiveWeightValues.1 hc).2 hp, ← Real.finset_prod_rpow _ (blkAb v lam' · p) fun _ _ => norm_nonneg _, Finset.filter_filter]
    refine Finset.prod_congr (Finset.filter_congr fun x _ => ⟨fun e => ⟨e ▸ (mem_positiveWeightValues.1 hc).2, e⟩, (·.2)⟩)
      fun x hx => by rw [(Finset.mem_filter.1 hx).2.2]
  · obtain ⟨hx, e⟩ := Finset.mem_filter.1 hx
    obtain ⟨⟨a, rfl⟩, -⟩ := mem_positiveWeightValues.1 hx
    exact mem_positiveWeightValues.2 ⟨⟨a, R.e a⟩, e⟩
end Ref
def md (lam lam' : Fin n → ℤ) (γ : ℤ → ℤ) (p : Sp n (Fv F v)) : ℝ :=
  ∏ c ∈ positiveWeightValues lam', blkAb v lam' c p ^ (rhoL lam' c - if 0 < γ c then rhoL lam (γ c) else 0)
def Fr (γ : ℤ → ℤ) (Y : Rp (leviSp v lam)) (ω : Rp (leviSp v lam')) (q : Y.Y →ₗ[ℂ] ω.Y) : Prop :=
  (∀ y, (∀ l, q (Y.π l y) = 0) → y = 0) ∧ ∀ (l : leviSp v lam) (h : l.1 ∈ parabolicSp v lam') y,
    q (Y.π l y) = (md lam lam' γ l.1 : ℂ) • ω.π ⟨pj lam' l.1, leviProjection_mem_leviSp h⟩ (q y)
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField Matrix Function PiTensorProduct
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer G1 G2 G4 Lt Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {lam lam' : Fin n → ℤ} {γ : ℤ → ℤ} {c : ℤ}
namespace SymplecticLeviDatum
variable (D : SymplecticLeviDatum v n)
def ins (y₀ : ∀ c : positiveWeightValues D.lam, (D.δ c).Y) (w : D.σ.Y) (c : positiveWeightValues D.lam) : (D.δ c).Y →ₗ[ℂ] D.Y :=
  (TensorProduct.mk ℂ _ _).flip w ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y₀ c
def Fr (D D' : SymplecticLeviDatum v n) (γ : ℤ → ℤ) (Ψ : D.Y →ₗ[ℂ] D'.Y) : Prop := (∃ y w, Ψ (tprod ℂ y ⊗ₜ w) ≠ 0) ∧
  ∀ p ∈ leviSp v D.lam, p ∈ parabolicSp v D'.lam → ∀ a h a' h', D.Comp p a h → D'.Comp p a' h' → ∀ t,
    Ψ (D.act a h t) = (md D.lam D'.lam γ p : ℂ) • D'.act a' h' (Ψ t)
end SymplecticLeviDatum
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField Matrix Function PiTensorProduct
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer G1 G2 G4 Lt Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {γ : ℤ → ℤ} {c : ℤ}
def ee (e : Fin m ↪o Fin n) : Fin m ⊕ Fin m ↪ Fin n ⊕ Fin n := e.toEmbedding.sumMap e.toEmbedding
theorem J_inc {A : Type} [CommRing A] (e : Fin m ↪o Fin n) :
    J (Fin n) A * inc A (ee e) = inc A (ee e) * J (Fin m) A := by
  ext x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [mul_apply, inc, ee, J, one_apply, Fintype.sum_sum_type, eq_comm] <;>
    rw [Finset.sum_eq_single y (fun b _ h => by simp [h.symm]) (by simp)] <;> split_ifs <;> simp_all
theorem blockExtension_mem_symplectic {A : Type} [CommRing A] (e : Fin m ↪o Fin n) (h : Sp m A) : Lt.ext (ee e) h.val ∈ Sp n A := by
  rw [SymplecticGroup.mem_iff, ext_T]
  have k : ∀ M : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) A, (inc A (ee e))ᵀ * (inc A (ee e) * M) = M :=
    fun M => by rw [← Matrix.mul_assoc, inc_inc, Matrix.one_mul]
  have k1 : ∀ M : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) A,
      J (Fin n) A * (inc A (ee e) * M) = inc A (ee e) * (J (Fin m) A * M) :=
    fun M => by rw [← Matrix.mul_assoc, J_inc, Matrix.mul_assoc]
  have k2 : (inc A (ee e))ᵀ * J (Fin n) A = J (Fin m) A * (inc A (ee e))ᵀ := by
    have := congrArg transpose (J_inc (A := A) e)
    simpa [J_transpose] using this
  have k3 : ∀ M : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) A, h.val * (J (Fin m) A * (h.valᵀ * M)) = J (Fin m) A * M :=
    fun M => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, SymplecticGroup.mem_iff.1 h.2]
  simp only [Lt.ext, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, k, k1, k2, k3, Matrix.one_mul, Matrix.mul_one]
  abel
def symplecticBlockEmbedding (e : Fin m ↪o Fin n) (h : Sp m (Fv F v)) : Sp n (Fv F v) := ⟨_, blockExtension_mem_symplectic e h⟩
theorem jSp_zero {e : Fin m ↪o Fin n} {h : Sp m (Fv F v)} {r : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop} (ir : ∀ i, ¬ r i i)
    (H : ∀ i j, r (ee e i) (ee e j) → h.val i j = 0) (i j) (k : r i j) : (symplecticBlockEmbedding e h).val i j = 0 := by
  have ne : i ≠ j := by rintro rfl; exact ir _ k
  by_cases a : i ∈ Set.range (ee e)
  · by_cases b : j ∈ Set.range (ee e)
    · obtain ⟨i, rfl⟩ := a; obtain ⟨j, rfl⟩ := b
      exact (blockExtension_apply_embedding _ _ _ _).trans (H _ _ k)
    · exact (ext_r _ _ _ b).trans (one_apply_ne ne)
  · exact (ext_l _ _ a _).trans (one_apply_ne ne)
theorem jSp_out {e : Fin m ↪o Fin n} (h : Sp m (Fv F v)) {i} (a : i ∉ Set.range e) (j) :
    (symplecticBlockEmbedding e h).val (.inl i) (.inl j) = (1 : Matrix _ _ (Fv F v)) i j :=
  (ext_l _ _ (by rintro ⟨x | x, k⟩ <;> simp [ee] at k; exact a ⟨x, k⟩) _).trans (by simp [one_apply])
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.RodierWhittakerHeredity
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals GelfandKazhdan FourierJacobiUniqueness AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AutomorphicRepresentationsGL.Lt
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} (D : SymplecticLeviDatum v n)
theorem jSp_o {m : ℕ} (e : Fin m ↪o Fin n) (h : Sp m (Fv F v)) {a b} (k : a ∉ Set.range (ee e) ∨ b ∉ Set.range (ee e)) :
    (symplecticBlockEmbedding e h).val a b = (1 : Matrix _ _ (Fv F v)) a b := k.elim (ext_l _ _ · _) (ext_r _ _ _)
end LocalHarmonicAnalysis.RodierWhittakerHeredity
end
end
