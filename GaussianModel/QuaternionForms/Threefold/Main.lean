import GaussianModel.QuaternionForms.Statement.Threefold
import GaussianModel.QuaternionForms.Threefold.Results
import GaussianModel.QuaternionForms.Threefold.Algebra.Frobenius
import GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Span

noncomputable section
namespace QuaternionForms.Threefold
open Walls Variety Set Filter MeasureTheory
open scoped Quaternion

variable {E E' : Type} [VField E] [VField E']

theorem ground_comap (j : E →ᵥ E') : (Pt.ground E').comap j.int = .ground E := j.pt_comp (.id _)

theorem eq_map {B B' R R' ι ι' : Type} [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] {Z : Variety B R ι} {P : Variety B' R' ι'}
    {π : Z.Hom P} {y y'} (e : Pt.comap π.base y' = y) {p : P.space y' → Z.space y} (h : ∀ x, (p x).1 = x.1.comap π.ring) : p = π.map e :=
  funext fun x => Subtype.ext (h x)

namespace Curve
variable {Y : Curve E} {φ f g : Y.Fn}

theorem Smooth.weight (a : Y.Smooth φ f) : SmoothOn (Y.Z.coords _) f (tsupport (φ * Y.w)) := fun x m => a x (tsupport_mul_subset_left m)

theorem Test.tests_mul_of_test (t : Y.Test φ) : Tests (Y.Z.coords _) (φ * Y.w) Y.c :=
  ⟨t.1.mul_smoothOn fun x m => Y.smooth_weight x (t.2 m), fun q k x m => (Y.positive q k x (t.2 (tsupport_mul_subset_left m))).smoothAt⟩

theorem Test.testCondition_mul (t : Y.Test φ) (a : Y.Smooth φ f) (b : Y.Smooth φ g) : Tests (Y.Z.coords _) (φ * Y.w) (.mul f g ::ₘ Y.c) :=
  tests_cons_iff.2 ⟨fun x m => ⟨a.weight x m, b.weight x m⟩, t.tests_mul_of_test⟩

variable {j : E →ᵥ E'} {Y' : Curve E'} {p : Y'.Z.space (.ground E') → Y.Z.space (.ground E)}

theorem Extends.pull (h : Y.Extends j Y' p) (t : Y.Test φ) (a : Y.Smooth φ f) (b : Y.Smooth φ g) :
    Y'.Test (φ ∘ p) ∧ Y'.Smooth (φ ∘ p) (f ∘ p) ∧ Y'.Smooth (φ ∘ p) (g ∘ p) ∧
      Y'.Z.Ω _ Y'.c (φ ∘ p * Y'.w) (f ∘ p) (g ∘ p) = (Pt.ground E').rot j.int (Y.Z.Ω _ Y.c (φ * Y.w) f g) := by
  obtain ⟨⟨π, base, s, e⟩, U, c, w⟩ := h
  have k : (Pt.ground E').comap π.base = .ground E := base ▸ ground_comap j
  obtain rfl := eq_map k e
  have l := tsupport_comp_subset_preimage φ (π.continuous_map k)
  exact ⟨⟨t.1.comp (π.isProperMap k s), U ▸ l.trans (preimage_mono t.2)⟩, fun x m => (π.pulls k).smoothAt (a _ (l m)),
    fun x m => (π.pulls k).smoothAt (b _ (l m)), by rw [c, w, ← base]; exact π.Ω_map k s (t.testCondition_mul a b)⟩

theorem Extends.trans {E'' : Type} [VField E''] {j' : E' →ᵥ E''} {Y'' p'} :
    Y.Extends j Y' p → Y'.Extends j' Y'' p' → Y.Extends (j'.comp j) Y'' (p ∘ p') := fun ⟨⟨π, b, s, e⟩, U, c, w⟩ ⟨⟨σ, b', s', e'⟩, U', c', w'⟩ =>
  ⟨⟨σ.comp π, by rw [Hom.comp_base, b, b']; rfl, s'.comp s, fun x => (e _).trans (congrArg _ (e' x))⟩, by rw [U', U]; rfl,
    by rw [c', c, Circles.map_comap], by rw [w', w]; rfl⟩

end Curve

theorem nonempty_product {n} (Y : Fin n → Curve E) : Nonempty (Product Y) :=
  let ⟨_, _, P, π, h, b, _⟩ := exists_product (fun j => (Y j).Z) (.refl _)
  ⟨⟨P, π, h, b, fun j => (π j).map (Hom.comap_eq (b j) _), fun _ _ => rfl⟩⟩

theorem Forms.unique (A A' : Forms E) : ∃ θ : ℍ ≃ₐ[ℝ] ℍ, A.D.map θ = A'.D ∧
    ∀ (Y : Curve E) (φ f g), Y.Test φ → Y.Smooth φ f → Y.Smooth φ g → θ (A.Ω Y φ f g) = A'.Ω Y φ f g := by
  let T : Set (ℍ × ℍ) := {p | ∃ (Y : Curve E) (φ f g : Y.Fn), (Y.Test φ ∧ Y.Smooth φ f ∧ Y.Smooth φ g) ∧ p = (A.Ω Y φ f g, A'.Ω Y φ f g)}
  have words n (p : Fin n → ℍ × ℍ) (h : ∀ j, p j ∈ T) : (List.ofFn p).prod.1.re = (List.ofFn p).prod.2.re := by
    obtain _ | n := n
    · rfl
    choose Y φ f g t e using h
    obtain ⟨P⟩ := nonempty_product Y
    have k := (A.circle P t).trans (A'.circle P t).symm
    rw [← MonoidHom.coe_fst, ← MonoidHom.coe_snd, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, funext e]
    exact k
  obtain ⟨θ, h⟩ := Circles.exists_automorphism (Submonoid.closure T) (fun _ a _ b => mul_mem a b) fun p m => by
    obtain ⟨l, h, rfl⟩ := Submonoid.exists_list_of_mem_closure m
    simpa only [List.ofFn_get] using words _ l.get fun j => h _ (l.get_mem j)
  have k (Y : Curve E) (φ f g t a b) : θ (A.Ω Y φ f g) = A'.Ω Y φ f g := h _ (Submonoid.subset_closure ⟨Y, φ, f, g, ⟨t, a, b⟩, rfl⟩)
  refine ⟨θ, Subalgebra.toSubmodule_injective ?_, k⟩
  rw [Subalgebra.map_toSubmodule, ← A.span, ← A'.span, Submodule.map_span]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨Y, φ, f, g, t, a, b, rfl⟩, rfl⟩
    exact ⟨Y, φ, f, g, t, a, b, (k Y φ f g t a b).symm⟩
  · rintro _ ⟨Y, φ, f, g, t, a, b, rfl⟩
    exact ⟨_, ⟨Y, φ, f, g, t, a, b, rfl⟩, k Y φ f g t a b⟩

namespace Forms
variable (A : Forms E) (A' : Forms E')

theorem mem {Y : Curve E} {φ f g} (t : Y.Test φ) (a : Y.Smooth φ f) (b : Y.Smooth φ g) : A.Ω Y φ f g ∈ A.D :=
  A.span.le (Submodule.subset_span ⟨Y, φ, f, g, t, a, b, rfl⟩)

end Forms

end QuaternionForms.Threefold
