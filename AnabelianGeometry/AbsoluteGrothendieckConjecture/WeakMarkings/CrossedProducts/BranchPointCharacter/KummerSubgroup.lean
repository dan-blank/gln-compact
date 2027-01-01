import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.CompatibleRoots

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA Topology
noncomputable section
open AbsoluteGrothendieck.L0 (Ctx Qb)
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (O : Place (Qb p) T.KK)

def spK (e : T.E) : Prop := ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1

def spP (s : ℕ → T.KK) (e : T.E) : Prop :=
  spK T O e ∧ ∀ k, congruentToConstant O.1 (T.act e (s k) / s k) (1 : Qb p)

theorem tower_act_inv_act (e : T.E) (z : T.KK) : T.act e⁻¹ (T.act e z) = z := by
  rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem tower_act_mul (e e' : T.E) (z : T.KK) : T.act (e * e') z = T.act e (T.act e' z) := by
  rw [map_mul]; rfl

theorem keepsPlace_mul {e e' : T.E} (h : spK T O e) (h' : spK T O e') : spK T O (e * e') := fun z => by
  rw [tower_act_mul, h', h]

theorem keepsPlace_inv {e : T.E} (h : spK T O e) : spK T O e⁻¹ := fun z => by
  rw [h (T.act e⁻¹ z), ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

variable {s : ℕ → T.KK}

theorem fixesRoots_inv (hs : ∀ k, s k ≠ 0) {e : T.E} (h : spP T O s e) : spP T O s e⁻¹ := by
  refine ⟨keepsPlace_inv T O h.1, fun k => ?_⟩
  have h1 := congruentToConstant_act_one T O (keepsPlace_inv T O h.1) (h.2 k)
  rw [map_div₀, tower_act_inv_act] at h1
  have h2 := (congruentToConstant_inv O.2.1 one_ne_zero h1).2
  rwa [inv_div, inv_one] at h2

end
end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
