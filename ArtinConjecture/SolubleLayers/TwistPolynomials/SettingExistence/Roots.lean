import ArtinConjecture.SolubleLayers.TwistPolynomials.SettingExistence.Generators
import ArtinConjecture.SolubleLayers.TwistPolynomials.SettingExistence.FieldOfValues
noncomputable section
namespace ArtinSoluble.G.MkFrame
open R Polynomial Pointwise Classical

section
variable {ι A : Type} [CommRing A]

theorem reflect_prod [Nontrivial A] (s : Finset ι) (α : ι → A) : (∏ i ∈ s, (X - C (α i))).reflect s.card = ∏ i ∈ s, (1 - C (α i) * X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, add_comm, reflect_mul _ _ (natDegree_X_sub_C_le _) (by simp), ih]
    simp

end

variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {Y : Slice D} (V : Values Y.toSliceRing) {w : Place p}

variable (hY : Y.Laws)
include hY

omit hY in
theorem smul_notMem (hw : w ∉ D.pR) {g} (hg : g ∈ D.Kc) : g • w ∉ D.pR := by
  rwa [(D.conjStable_basePlaces.isStable D.isGoodModulus_basePlaces.stable).smul_mem_iff hg]

end ArtinSoluble.G.MkFrame
