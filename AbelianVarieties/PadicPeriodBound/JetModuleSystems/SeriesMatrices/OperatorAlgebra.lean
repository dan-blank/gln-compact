import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.Representatives

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {b : Base} {V : Type} [Fintype V] {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {ι κ μ ν ν' : ExponentialSizeIndexSets b}
  {a a' a'' : MonomialBoxLevel b V} {φ φ' : LaurentMatrixFamily V k κ ι} {θ θ' : Mat k (amb κ a) (amb ι a)}
abbrev MonomialBoxLevel.sd (a : MonomialBoxLevel b V) : BoxSides b (Option V) := ⟨a.s, a.pos, a.small⟩
def RepresentsSeriesMatrix (a : MonomialBoxLevel b V) (φ : LaurentMatrixFamily V k κ ι) (θ : Mat k (amb κ a) (amb ι a)) : Prop := ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), Rep ε (a.s j) (φ j) (θ j)
def LevelSeriesMatrixCondition (a : MonomialBoxLevel b V) (m : ℕ → ℕ) (φ : LaurentMatrixFamily V k κ ι) : Prop := ∃ w : ℕ → ℝ, (amb ι a).Lil (fun j => w j * bv (a.s j)) ∧
  ∀ᶠ j in (b.U : Filter ℕ), ∃ W, IsSmallSubspace (w j) W ∧ MapsOrderModulo (m j) (a.s j none) (φ j) W
abbrev Pole (a : MonomialBoxLevel b V) (φ : LaurentMatrixFamily V k κ ι) := LevelSeriesMatrixCondition a (a.s · none) φ
theorem sim_of (h : (ι.mul ν).Sim (κ.mul ν)) : ι.Sim κ := Tendsto.congr (fun j => by
  simp only [card_prod, Nat.cast_mul, ← sub_mul]; exact mul_div_mul_right _ _ (ν.pos j).ne') h
theorem functionMatrix_mul {R α β γ : Type} [CommRing R] [Fintype β] (f : β → γ) (g : α → β) : mx R f * mx R g = mx R (f ∘ g) := by
  ext; simp [mx, mul_apply]
theorem functionMatrix_kronecker {R α β γ : Type} [CommRing R] [DecidableEq γ] (f : α → β) : mx R f ⊗ₖ (1 : Matrix γ γ R) = mx R (Prod.map f id) := by
  ext x y; simp [mx, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl
theorem functionMatrix_id₂ {R α : Type} [CommRing R] [DecidableEq α] : mx R (fun a : α => a) = 1 := by ext; simp [mx, one_apply]
theorem mul_functionMatrix {R α β γ : Type} [CommRing R] [Fintype β] (t : Matrix γ β R) (g : α → β) : t * mx R g = t.submatrix id g := by
  ext; simp [mx, mul_apply]
theorem permMatrix_mul_eq_submatrix {R α β γ : Type} [CommRing R] [Fintype β] (e : β ≃ γ) (t : Matrix β α R) : mx R e * t = t.submatrix e.symm id := by
  ext; simp [mx, mul_apply, ← e.symm_apply_eq]
def sw (α β γ : Type) : (α × β) × γ ≃ (α × γ) × β := ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
theorem quasiIso_swap₂ : IsQuasiIsomorphism₂ (swM k ι ν μ) := IsQuasiIsomorphism₂.equiv (ι := (ι.mul ν).mul μ) (κ := (ι.mul μ).mul ν) fun _ => sw _ _ _
def Den (a : MonomialBoxLevel b V) (D : ∀ j, MvPolynomial (Option V) (k j)) : Prop := (∀ᶠ j in (b.U : Filter ℕ), D j ≠ 0) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ v, ((D j).degreeOf v : ℝ) ≤ ε * a.s j v
variable (S : Sys W b k)
theorem op_congr {θ θ' : Mat k κ ι} (h : IsQuasiIsomorphism₂ θ) (e : ∀ᶠ j in (b.U : Filter ℕ), θ j = θ' j) : S.op θ' = S.op θ := S.op_nr _ _ h (.of_eq e)
theorem op_comm {κ' : ExponentialSizeIndexSets b} {A : Mat k μ κ} {B : Mat k κ ι} {A' : Mat k μ κ'} {B' : Mat k κ' ι} (p : IsQuasiIsomorphism₂ A) (q : IsQuasiIsomorphism₂ B) (p' : IsQuasiIsomorphism₂ A') (q' : IsQuasiIsomorphism₂ B')
    (n : IsNearMatrix (fun j => A j * B j) fun j => A' j * B' j) (x) : S.op A (S.op B x) = S.op A' (S.op B' x) := by
  rw [← S.op_mul _ _ p q, ← S.op_mul _ _ p' q', S.op_nr _ _ (p.mul q) n]
theorem op_bij {θ : Mat k κ ι} (h : IsQuasiIsomorphism₂ θ) : Function.Bijective (S.op θ) := let ⟨η, q, _, n⟩ := h.inv
  ⟨(S.op_iso θ h).1.injective, fun y => ⟨S.op η y, by rw [← S.op_mul _ _ h q, S.op_nr _ _ .one n, S.op_one]⟩⟩
theorem inv_eq {f : S.X ι → S.X κ} (h : f.Bijective) {x y} : inv S f y = x ↔ y = f x :=
  ⟨fun e => e ▸ (@Function.rightInverse_invFun _ _ ⟨0⟩ _ h.2 y).symm, fun e => e ▸ @Function.leftInverse_invFun _ _ ⟨0⟩ _ h.1 x⟩

end JetModuleSystems.S
