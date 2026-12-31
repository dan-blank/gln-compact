import GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Defs
import GaussianModel.FormsAsCovers.SheafTests.PatchFarTest

namespace FormsAsCovers.Tests.Sheaves
variable {P : Type} (T : Sheaves P) (S : P → ℝ)

inductive Meet : (P → ℝ) → (P → ℝ) → Prop
  | of {D D' : P → ℝ} (c : ℝ) : T.Eff D → T.Eff D' → D ⊓ D' ∈ T.Div → 0 ≤ c → (∀ p, min (D p) (D' p) ≤ c * S p) → Meet D D'
  | symm {D D' : P → ℝ} : Meet D D' → Meet D' D
  | add {D E E' : P → ℝ} : Meet D E → Meet D E' → Meet D (E + E')

structure DoubleCones where
  cone : (P → ℝ) → (P → ℝ) → T.Ob
  comm {D D' : P → ℝ} : T.Meet S D D' → cone D D' = cone D' D
  liesOn {D D' : P → ℝ} : T.Meet S D D' → T.LiesOn S (cone D D')
  kills {D D' : P → ℝ} : T.Meet S D D' → T.Kills ((2 : ℝ) • D) (cone D D')
  add {D E E' : P → ℝ} : T.Meet S D E → T.Meet S D E' → T.Ext (T.twist (-E') (cone D E)) (cone D (E + E')) (cone D E')
  swap {D E E' : P → ℝ} : T.Meet S D E → T.Meet S D E' → T.cone E' (cone D E) = T.cone E (cone D E')
  single {D E : P → ℝ} : T.Eff D → T.Eff E → Below D S → ∃ M, T.LiesOn S M ∧ cone D E = T.cone E M

variable {T S} {U V W D : P → ℝ} {t : T.Ob → ℝ} {a : ℝ}

theorem Meet.eff (h : T.Meet S U V) : T.Eff U ∧ T.Eff V := by
  induction h with
  | of _ a b => exact ⟨a, b⟩
  | symm _ h => exact h.symm
  | add _ _ h k => exact ⟨h.1, add_mem h.2.1 k.2.1, add_nonneg h.2.2 k.2.2⟩

namespace DoubleCones
variable (F : T.DoubleCones S) (ht : T.IsTest (T.LiesOn S) a t)
include ht

theorem congr (b : Below D S) (f : T.Flat S V) (g : T.Flat S W) (h : T.Meet S V D ∧ T.Meet S V U) (k : T.Meet S W D ∧ T.Meet S W U)
    (sup : V ⊔ W ∈ T.Div) (eq : ∀ p, 0 < U p → V p = W p) : t (F.cone V (D + U)) = t (F.cone W (D + U)) := by
  have q := thick_liesOn (T := T) S
  suffices ∀ {V X}, T.Flat S V → T.Meet S V D ∧ T.Meet S V U → X ∈ T.Div → V ≤ X → (∀ p, 0 < U p → X p = V p) → t (F.cone V (D + U)) = t (F.cone U X) from
    (this f h sup le_sup_left (by simp +contextual [eq])).trans (this g k sup le_sup_right (by simp +contextual [eq])).symm
  intro V X f ⟨m₁, m₂⟩ x l eq
  have h := m₁.add m₂
  have e := m₂.eff.2
  have z : U ⊓ (X - V) = 0 := funext fun p => (e.2 p).eq_or_lt.elim (fun z => by simp [← z, l p]) fun h => by simpa [eq p h] using h.le
  have m : T.Meet S U (X - V) := .of 0 e ⟨sub_mem x f.div, sub_nonneg.2 l⟩ (z ▸ zero_mem _) le_rfl fun p => (congrFun z p).le.trans (by simp)
  have z₂ : (2 : ℝ) • U ⊓ (2 : ℝ) • (X - V) = 0 := funext fun p => (mul_min_of_nonneg _ _ zero_le_two).symm.trans (mul_eq_zero_of_right _ (congrFun z p))
  have zero := T.kills_inf (eff_smul e two_pos.le) (eff_smul m.eff.2 two_pos.le) (z₂ ▸ zero_mem _) (F.kills m) (F.comm m ▸ F.kills m.symm)
  rw [z₂, smul_zero] at zero
  obtain ⟨M, on, c⟩ := F.single m₁.eff.2 h.eff.1 b
  have x := ht.1 (F.add m m₂.symm) (q.twist _ (F.liesOn m)) (F.liesOn (m.add m₂.symm)) (F.liesOn m₂.symm)
  have y := ht.1 (F.add m₁ m₂) (q.twist _ (F.liesOn m₁)) (F.liesOn h) (F.liesOn m₂)
  rw [sub_add_cancel, ht.1.zero (q.twist _ (F.liesOn m)) (T.kills_zero.1 (T.kills_twist _ zero))] at x
  rw [F.comm m₁, F.comm m₂, c, ← T.cone_twist h.eff.1 (neg_mem e.1)] at y
  replace on := q.twist (-U) on
  linarith [ht.1 (T.ext_cone h.eff.1 _) (q.twist _ on) on (q.cone h.eff.1 on), f.neg.test_twist ht on]

end DoubleCones
end FormsAsCovers.Tests.Sheaves
