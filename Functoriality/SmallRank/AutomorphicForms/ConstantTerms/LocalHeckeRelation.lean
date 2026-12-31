import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeIntegralRelation
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FixedComponents
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeckeIntegralRelation
open AdelicSymplecticBasics
variable {n : ℕ} {β : Blocks n}
section alg
variable {A : Type} [CommRing A]
theorem mem_levi {y : GL (Fin n) A} :
    y ∈ (β.levi (A := A)).range ↔ ∀ a b, β.blk a ≠ β.blk b → y.val a b = 0 := by
  constructor
  · rintro ⟨l, rfl⟩ a b h
    simp [Blocks.levi_val, Blocks.leviMatrix, h.symm]
  · intro h
    obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := y) fun a b e => h a b e.ne'
    refine ⟨l, Units.ext (Matrix.ext fun a b => ?_)⟩
    rw [Blocks.levi_val, Blocks.leviMatrix]
    split_ifs with e
    · exact (hl.2 _ ⟨a, rfl⟩ ⟨b, e⟩).symm
    · exact (h a b (Ne.symm e)).symm
theorem levi_closed [TopologicalSpace A] [T2Space A] :
    IsClosed ((β.levi (A := A)).range : Set (GL (Fin n) A)) := by
  have : ((β.levi (A := A)).range : Set (GL (Fin n) A)) =
      ⋂ a, ⋂ b, ⋂ _ : β.blk a ≠ β.blk b, {y | y.val a b = 0} := by
    ext y; simpa using mem_levi
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (gl_entry_cont a b) continuous_const
theorem levi_scalar (t : Fin β.r → Aˣ) :
    β.levi (fun i => GeneralLinearGroup.scalar _ (t i)) = dg fun a => t (β.blk a) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Blocks.levi_val, Blocks.leviMatrix, diagonalGL_val]
  by_cases h : a = b
  · subst h; simp
  · rw [diagonal_apply_ne _ h]
    split_ifs
    · simp [h]
    · rfl
theorem borel_exists_leviComponent_unitriangular_mul_diag {u : GL (Fin n) A} (hu : UniT u) (t : Fin n → Aˣ) : ∃ l, β.HasLeviComponent l (u * dg t) :=
  β.exists_hasLeviComponent fun a b hab => by
    have hba : b < a := lt_of_not_ge fun h => absurd (β.mono h) (not_le.2 hab)
    show (u.val * diagonal _ : Matrix _ _ _) a b = 0
    rw [Matrix.mul_diagonal, hu a b hba.le, Matrix.one_apply_ne hba.ne', zero_mul]
end alg
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {v : Pl F}
def zB (β : Blocks n) (v : Pl F) (i : Fin β.r) : ∀ j, GL (β.B j) (Fv F v) :=
  fun j => GeneralLinearGroup.scalar _ (if j = i then unif v else 1)
def LeviModulusCharacter (l : ∀ i, GL (β.B i) (Fv F v)) : ℂ := ∏ i, (‖(l i).val.det‖ : ℂ) ^ (-2 * β.rho i)
end SymplecticTransfer.HeckeIntegralRelation
