import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Unipotence
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative PadicInt
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (Up differenceDegreeBelow toZMod_eq_zero_iff_norm_lt_one isLocallyConstant_toZMod₃)
variable {p : ℕ} [Fact p.Prime]
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem isLocallyConstant_Dl_append_singleton {h : Q → ZMod p} (c : IsLocallyConstant h) (l : List Q) (y) : IsLocallyConstant fun q => IteratedDifference₂ (l ++ [q]) h y := by
  induction l generalizing y with
  | nil => exact (c.comp_continuous (continuous_id.mul continuous_const)).sub (.const _)
  | cons x l ih => exact (ih _).sub (ih _)
variable (p) in
def fixesHomsModP (κ : Q → Q) : Prop := ∀ ψ : Q → ZMod p, IsLocallyConstant ψ → (∀ a b, ψ (a * b) = ψ a + ψ b) → ∀ q, ψ (κ q) = ψ q
theorem differenceDegreeBelow_comp_sub_of_fixes_homs (κ : MulAut Q) (hκ : fixesHomsModP p κ) (k : ℕ) : ∀ h : Q → ZMod p, IsLocallyConstant h → differenceDegreeBelow (k + 1) h → differenceDegreeBelow k (h ∘ κ - h) := by
  induction k with
  | zero =>
    intro h _ K l n
    obtain rfl := List.length_eq_zero_iff.1 n
    funext y
    simpa [IteratedDifference₂] using congrFun (K [κ y * y⁻¹] rfl) y
  | succ k ih =>
    intro h c K l n
    obtain ⟨l, x, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at n)
    have n' : l.length = k := by simpa using n
    have E : IteratedDifference₂ [x] (h ∘ κ - h) = (IteratedDifference₂ [κ x] h ∘ κ - IteratedDifference₂ [κ x] h) + (IteratedDifference₂ [κ x] h - IteratedDifference₂ [x] h) := funext fun y => by
      simp only [IteratedDifference₂, Pi.sub_apply, Pi.add_apply, Function.comp, map_mul]; ring
    rw [SurfaceGroupOuterActions.B.dl_append, E, SurfaceGroupOuterActions.B.iteratedDifference_add₄, ih (IteratedDifference₂ [κ x] h) ((c.comp_continuous (continuous_const.mul continuous_id)).sub c) (fun m a => by rw [← SurfaceGroupOuterActions.B.dl_append]; exact K _ (by simp [a])) l n',
      zero_add, SurfaceGroupOuterActions.B.iteratedDifference_sub₅, ← SurfaceGroupOuterActions.B.dl_append, ← SurfaceGroupOuterActions.B.dl_append, sub_eq_zero]
    refine funext fun y => hκ _ (isLocallyConstant_Dl_append_singleton c l y) (fun a b => ?_) x
    have : IteratedDifference₂ [a * b] h = IteratedDifference₂ [b, a] h + (IteratedDifference₂ [a] h + IteratedDifference₂ [b] h) := funext fun y => by simp only [IteratedDifference₂, Pi.add_apply, mul_assoc]; ring
    rw [SurfaceGroupOuterActions.B.dl_append, this, SurfaceGroupOuterActions.B.iteratedDifference_add₄, SurfaceGroupOuterActions.B.iteratedDifference_add₄, ← SurfaceGroupOuterActions.B.dl_append, ← SurfaceGroupOuterActions.B.dl_append, ← SurfaceGroupOuterActions.B.dl_append, K _ (by simp [n']), zero_add, Pi.add_apply]
end
variable (Y : InertiaTripod p)
end ProPGrothendieck.IR.J2
