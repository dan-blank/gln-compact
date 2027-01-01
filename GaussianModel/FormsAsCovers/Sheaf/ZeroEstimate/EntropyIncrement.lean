import GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.Defs
import GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section

namespace FormsAsCovers.Sheaf.Zero
open GaussianFoundations.Laurent QuaternionForms Grand.Variety Finset MulOpposite
open scoped Pointwise ENNReal

variable {F Ω ι α : Type} [OpField F] [OpField Ω] [MulAction 𝔖 α] {X X' Y : Submodule Ωᵐᵒᵖ (ι → Ω)} {A B C : Finset ι} {q : ι → Ω}

def killed (q : ι → Ω) (B : Finset ι) : Submodule Ωᵐᵒᵖ (ι → Ω) :=
  ⨅ v ∈ B, (DistribSMul.toLinearMap Ωᵐᵒᵖ Ω (q v)).ker.comap (.proj v)

@[simp] theorem mem_killed {x} : x ∈ killed q B ↔ ∀ v ∈ B, q v * x v = 0 := by simp [killed]

theorem killed_le (h : B ⊆ C) : killed 1 C ≤ killed q B := fun x m => mem_killed.2 fun v b => by
  rw [show x v = 0 by simpa using mem_killed.1 m v (h b), mul_zero]

theorem killed_insert [DecidableEq ι] (v) : killed q (insert v B) = killed q B ⊓ killed q {v} := by ext; simp [and_comm]

theorem Rk_killed : Rk X (killed 1 B) = Rk (X.map (.funLeft Ωᵐᵒᵖ Ω (Subtype.val : B → ι))) ⊥ := by
  rw [Rk.map_bot]; congr 1; ext; simp [funext_iff]

@[simp] theorem Rk_killed_ne : Rk X (killed 1 B) ≠ ∞ := by rw [Rk_killed]; simp

def Over (z : α) (X : Submodule Ωᵐᵒᵖ (ι → Ω)) : Prop := ∀ g : 𝔖, g • z = z → ∀ x ∈ X, g • x ∈ X

theorem Over.killed {z : α} (h : Over z X) (B) : Over z (X ⊓ killed 1 B) := fun g e x m =>
  ⟨h g e x m.1, mem_killed.2 fun v b => by simp [show x v = 0 by simpa using mem_killed.1 m.2 v b]⟩

theorem Over.Rk_eq {z : α} (h : Over z X) {v} (a : q v ⫫ z) : Rk X (Zero.killed q {v}) = .ofReal ‖q v‖ * Rk X (Zero.killed 1 {v}) := by
  let I : RIdeal Ω := X.map (.proj v)
  obtain ⟨e, -, c⟩ := saturated_iff_img.1 (Rk.closed_closure I)
  obtain ⟨g, f, b⟩ := a.symm.exists_copy e
  have le : I ≤ img (g • e) := Submodule.map_le_iff_le_comap.2 fun x m => by
    obtain ⟨y, k⟩ := mem_img.1 (c ▸ Rk.le_closure I ⟨_, h g⁻¹ (inv_smul_eq_iff.2 f.symm) x m, rfl⟩)
    exact mem_img.2 ⟨g • y, by simpa using congrArg (g • ·) k⟩
  have null : Rk (img (g • e)) I = 0 := by
    have := Rk.add_of_le le bot_le
    rw [← Rk.closure_left I, c] at this
    exact (ENNReal.add_left_inj (a := .ofReal ‖e‖) (by simp)).1 (by simpa using this)
  have k (q : ι → Ω) : Rk X (Zero.killed q {v}) = .ofReal ‖q v * g • e‖ := by
    rw [Zero.killed, Finset.iInf_singleton, ← Rk.map_left,
      (Rk.mono_left le).antisymm ((Rk.triangle _ I _).trans (by rw [null, zero_add])), ← Rk.map_bot, ← rkOf_field, ← Rk_img]
    congr 1; ext; simp [mem_img, Dvd.dvd, mul_assoc, eq_comm]
  simp [k, b.symm.rank_mul]

theorem core [DecidableEq ι] {z : α} (h : Over z X) {g : ι → Ω} {ε : ℝ} (le : X ≤ X') (mul : ∀ x ∈ X, g * x ∈ X') (unit : ∀ u ∈ A, IsUnit (g u))
    (hq : ∀ v ∈ B, q v ⫫ z ∧ ‖q v‖ = ε ∧ q v * g v = 0) (a : A ⊆ C) (b : B ⊆ C) :
    .ofReal ε * Rk X (killed 1 B) + Rk X (killed 1 C) ≤ .ofReal ε * ∑ v ∈ B, Rk (X ⊓ killed 1 A) (killed 1 {v}) + Rk X' (killed 1 C) := by
  have low : .ofReal ε * Rk X (killed 1 B) ≤ Rk X (killed q B) := by
    clear b
    induction B using Finset.induction_on with
    | empty => simp [killed]
    | insert v B _ i =>
      obtain ⟨⟨a, rfl, -⟩, r⟩ := (Finset.forall_mem_insert ..).1 hq
      rw [killed_insert, killed_insert, Rk.inf_right, Rk.inf_right, mul_add, ← (h.killed B).Rk_eq a]
      exact add_le_add (i r) (Rk.mono_left (inf_le_inf_left _ (killed_le le_rfl)))
  have up : Rk (X ⊓ killed 1 A) (killed q B) ≤ .ofReal ε * ∑ v ∈ B, Rk (X ⊓ killed 1 A) (killed 1 {v}) := by
    rw [mul_sum, show killed q B = B.inf (killed q {·}) by ext; simp [Finset.inf_eq_iInf]]
    exact (Rk.finsetInf_le ..).trans (sum_le_sum fun v m => by rw [(h.killed A).Rk_eq (hq v m).1, (hq v m).2.1])
  have inj : Rk X (killed 1 A) ≤ Rk (X' ⊓ killed q B) (killed 1 A) := by
    refine le_trans ?_ (Rk.mono_left (X := X.map (.mulLeft Ωᵐᵒᵖ g)) (Submodule.map_le_iff_le_comap.2 fun x m =>
      ⟨mul x m, mem_killed.2 fun v b => by simp [← mul_assoc, (hq v b).2.2]⟩))
    rw [Rk.map_left]
    exact Rk.anti_right fun x m => mem_killed.2 fun u a => by simpa [(unit u a).mul_right_eq_zero] using mem_killed.1 m u a
  have split Y : Rk X' Y = Rk X Y + Rk X' (X ⊔ Y) := by rw [← Rk.sup_left, sup_eq_right.2 le]
  have key : Rk X (killed q B) ≤ Rk (X ⊓ killed 1 A) (killed q B) + Rk X' (X ⊔ killed 1 C) := by
    refine ENNReal.le_of_add_le_add_left (a := Rk X (killed 1 A)) (by simp) ?_
    rw [← add_assoc, ← Rk.inf_right, add_comm]
    refine (add_le_add (Rk.mono_left le) inj).trans ?_
    rw [← Rk.inf_right, split, inf_comm]
    exact add_le_add le_rfl (Rk.anti_right (sup_le_sup_left (le_inf (killed_le a) (killed_le b)) _))
  rw [split, add_comm (Rk X _), ← add_assoc]
  exact add_le_add (low.trans (key.trans (add_le_add up le_rfl))) le_rfl

variable {p : ι → F →ₒ Ω} {T Φ : Set F}

end FormsAsCovers.Sheaf.Zero
