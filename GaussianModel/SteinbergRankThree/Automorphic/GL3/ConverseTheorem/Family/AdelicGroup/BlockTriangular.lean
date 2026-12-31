import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup.Characters

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Matrix

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {a b g u κ : G k n} {S S' : Set (Option (Place k))} {v : Place k} {ψ : AddChar (Adele k) Circle}

open Grp

section
variable (e : r + s = n) (h h' : G k r) (x x' : Matrix (Fin s) (Fin r) (Adele k)) (g g' : G k s)

@[simp] theorem val_split_inl (i) : (split e (.inl i)).1 = i.1 := rfl
@[simp] theorem val_split_inr (i) : (split e (.inr i)).1 = r + i.1 := rfl

theorem forall_split {P : Fin n → Prop} : (∀ i, P i) ↔ (∀ i, P (split e (.inl i))) ∧ ∀ i, P (split e (.inr i)) :=
  (split e).surjective.forall.trans Sum.forall

theorem Grp.coe_block : (block e h x g).1 = Matrix.reindex (split e) (split e) (Matrix.fromBlocks h.1 0 x g.1) := rfl

@[simp] theorem block_apply (i j) : block e h x g (split e i) (split e j) = Matrix.fromBlocks h.1 0 x g.1 i j := by
  simp [Grp.coe_block]

theorem block_mul : block e h x g * block e h' x' g' = block e (h * h') (x * h'.1 + g.1 * x') (g * g') :=
  Units.ext (by simp [Grp.coe_block, Matrix.fromBlocks_multiply])

@[simp] theorem block_one : block e (1 : G k r) 0 1 = 1 := Units.ext (by simp [Grp.coe_block])

theorem block_inv : (block e h x g)⁻¹ = block e h⁻¹ (-(g⁻¹.1 * x * h⁻¹.1)) g⁻¹ := inv_eq_of_mul_eq_one_left (by
  rw [block_mul, inv_mul_cancel, inv_mul_cancel, Matrix.neg_mul, Matrix.mul_assoc _ _ h.1, Units.inv_mul, Matrix.mul_one,
    neg_add_cancel, block_one])

theorem block_inj : block e h x g = block e h' x' g' ↔ h = h' ∧ x = x' ∧ g = g' := by
  simp only [Units.ext_iff, Grp.coe_block, EmbeddingLike.apply_eq_iff_eq, Matrix.fromBlocks_inj, true_and]

theorem det_block : (block e h x g).1.det = h.1.det * g.1.det := by
  rw [Grp.coe_block, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

theorem Grp.one_split (i j) : (1 : Matrix (Fin n) (Fin n) (Adele k)) (split e i) (split e j) = Matrix.fromBlocks 1 0 0 1 i j := by
  simp [Matrix.one_apply]

theorem block_mem_Uni : block e h x g ∈ Uni k n ↔ h ∈ Uni k r ∧ x = 0 ∧ g ∈ Uni k s := by
  change (∀ i j : Fin n, j.1 ≤ i.1 → _) ↔ (∀ i j : Fin r, j.1 ≤ i.1 → _) ∧ _ ∧ ∀ i j : Fin s, j.1 ≤ i.1 → _
  have h1 (i : Fin s) (j : Fin r) : j.1 ≤ r + i.1 := by omega
  simp only [forall_split e, val_split_inl, val_split_inr, block_apply, Units.val_one, one_split, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  simp [h1, forall_and, ← Matrix.ext_iff]

theorem block_mem_Mir (hs : 0 < s) :
    block e h x g ∈ MirabolicSubgroup₄ k n ↔ (∀ i j, i.1 + 1 = s → x i j = 0) ∧ g ∈ MirabolicSubgroup₄ k s := by
  change (∀ i j : Fin n, _) ↔ _ ∧ ∀ i j : Fin s, _
  have h1 (i : Fin r) : i.1 + 1 ≠ n := by omega
  have h2 (i : Fin s) : r + i.1 + 1 = n ↔ i.1 + 1 = s := by omega
  simp only [forall_split e, val_split_inl, val_split_inr, block_apply, Units.val_one, one_split, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂]
  simp [h1, h2, forall_and]

theorem Grp.block_entry_mem (R : Subring (Adele k)) :
    (∀ i j, block e h x g i j ∈ R) ↔ (∀ i j, h i j ∈ R) ∧ (∀ i j, x i j ∈ R) ∧ ∀ i j, g i j ∈ R := by
  simp [forall_split e, forall_and, and_assoc]

theorem block_mem_global :
    block e h x g ∈ global k n ↔ h ∈ global k r ∧ (∀ i j, ∃ a, principal k a = x i j) ∧ g ∈ global k s := by
  simp only [mem_global_iff]
  exact block_entry_mem e h x g (principal k).range

theorem block_mem_real [IsImaginaryQuadratic k] : block e h x g ∈ real k n ↔ h ∈ real k r ∧ (∀ i j, x i j ∈ realAdeles k) ∧ g ∈ real k s := by
  simp only [mem_real_iff, block_entry_mem]

theorem Grp.infPart_block (hx : ∀ i j, (x i j).1 = 0) : (infPart (block e h x g)).1 =
    Matrix.reindex (split e) (split e) (Matrix.fromBlocks (infPart h).1 0 0 (infPart g).1) :=
  Matrix.ext (by simp [forall_split e, hx])

theorem Grp.hasOrder_block (hh : HasOrder h v 0) (hx : ∀ i j, x i j ∈ intAt v) (hg : HasOrder g v 0) :
    HasOrder (block e h x g) v 0 :=
  ⟨(block_entry_mem e h x g (intAt v)).2 ⟨hh.1, hx, hg.1⟩, by simp [det_block, hh.2, hg.2]⟩

theorem block_mem_maximalCompact (hh : h ∈ Kmax k r) (hg : g ∈ Kmax k s) : block e h 0 g ∈ Kmax k n := by
  refine ⟨?_, fun v => hasOrder_block e h 0 g (hh.2 v) (fun _ _ => zero_mem _) (hg.2 v)⟩
  have h1 : _ * _ᴴ = _ := Matrix.mem_unitaryGroup_iff.1 hh.1
  have h2 : _ * _ᴴ = _ := Matrix.mem_unitaryGroup_iff.1 hg.1
  simp [infPart_block e h 0 g fun _ _ => rfl, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, h1, h2]

end

variable (e : r + (m + 1) = n) (y y' : Fin m → Fin r → Adele k) (h h' : G k r) (z : Fin r → Adele k) (g g' : G k (m + 1))

@[simp] theorem shear_zero : shear e (0 : Fin m → Fin r → Adele k) = 1 := by
  rw [shear, ← block_one e, block_inj]
  exact ⟨rfl, Matrix.ext fun i j => by cases i using Fin.lastCases <;> simp, rfl⟩

end AutomorphicGLn.Family
