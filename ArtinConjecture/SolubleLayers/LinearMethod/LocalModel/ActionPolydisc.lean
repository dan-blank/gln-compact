import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCover
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.TransformationLaw
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.L.Loc.LocalModelAction
open C.Rec C.Rec.Disc
open scoped C.Rec.Symb
variable {p : ℕ} [Fact p.Prime] {ι κ X Y : Type} {ε ρ : ℝ}

def poleCongr (e : κ ≃ ι) : Pole p ι ≃ Pole p κ where
  toFun := subPole e
  invFun := subPole e.symm
  left_inv a := Pole.ext (funext fun i => by simp [subPole])
  right_inv a := Pole.ext (funext fun i => by simp [subPole])

def renameVariables (e : κ ≃ ι) : M p κ →L[ℂ_[p]] M p ι :=
  LinearMap.mkContinuous ⟨⟨fun α => ⟨⟨fun b => α (subPole e b), continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_cofinite]; exact α.tendsto.comp (poleCongr e).injective.tendsto_cofinite⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1
    fun α => by rw [one_mul]; exact M.norm_le_iff.2 fun b => Symb.apply_le α _

@[simp] theorem rename_apply₂ (e : κ ≃ ι) (α : M p κ) (b) : renameVariables e α b = α (subPole e b) := rfl

theorem rename_single (e : κ ≃ ι) (a : Pole p κ) : renameVariables e (.single a) = .single (subPole e.symm a) := by
  classical
  ext b
  rw [rename_apply₂, M.single_apply, M.single_apply]
  exact if_congr (poleCongr e).eq_symm_apply.symm rfl rfl

variable [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y}

theorem isMor_of_coordinates_eq {R : Subring ℂ_[p]} {e : κ → ι} {φ : X → Y} (h : ∀ x k, E.T (φ x) k = D.T x (e k)) : D.IsMor E R φ :=
  fun k a => by simp only [h]; exact T_mem _ _

theorem renameVariables_mul {e : κ ≃ ι} {φ : X → Y} (h : ∀ x k, E.T (φ x) k = D.T x (e k)) {g : Y → ℂ_[p]} (hg : g ∈ E.int) (α) :
    renameVariables e (E.mul g α) = D.mul (g ∘ φ) (renameVariables e α) := by
  refine Symb.semilinear (isMor_of_coordinates_eq h) _ (fun b a => ?_) hg α
  rw [show E.mon b ∘ φ = D.mon (b ∘ e.symm) from funext fun x => Fintype.prod_equiv e _ _ (by simp [h]), Symb.mul_mon]
  ext c
  simp only [rename_apply₂, Symb.shift_apply]
  congr 1
  exact Pole.ext (funext fun i => by simp [subPole])

variable [DecidableEq ι] [DecidableEq κ]

theorem renameVariables_inv {e : κ ≃ ι} {φ : X → Y} (h : ∀ x k, E.T (φ x) k = D.T x (e k)) {P : κ → Y → ℂ_[p]} (hP : E.IsSys P) :
    renameVariables e (E.inv P) = D.inv fun i => P (e.symm i) ∘ φ := by
  have near {ε a A} (k : E.Near P ε a A) :
      D.Near (fun i => P (e.symm i) ∘ φ) ε (subPole e.symm a) ((A.map (· ∘ φ)).submatrix e.symm e.symm) :=
    ⟨k.1, fun i j => (isMor_of_coordinates_eq h).comp_mem (k.2.1 _ _), fun i x => by
      simpa [Matrix.mulVec, dotProduct, pows, h, subPole, ← e.sum_comp] using k.2.2 (e.symm i) (φ x)⟩
  have sys : D.IsSys fun i => P (e.symm i) ∘ φ := by
    obtain ⟨h1, ε, hε, a, A, k⟩ := hP
    exact ⟨fun i => (isMor_of_coordinates_eq h).comp_mem (h1 _), ε, hε, _, _, near k⟩
  refine Symb.eq_of_close fun ε hε => M.norm_le_iff.2 fun b => ?_
  obtain ⟨a, A, k⟩ := hP.exists_near hε
  have := sys.norm_inv_sub (near k)
  rw [Matrix.det_submatrix_equiv_self, Symb.det_comp, ← rename_single, ← renameVariables_mul h (Symb.det_mem k.2.1)] at this
  simpa using Symb.ultra_sub (M.norm_le_iff.1 (hP.norm_inv_sub k) (subPole e b)) (M.norm_le_iff.1 this b)

end ArtinSoluble.L.Loc.LocalModelAction
