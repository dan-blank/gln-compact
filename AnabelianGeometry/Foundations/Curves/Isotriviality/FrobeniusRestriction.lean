import Mathlib
import AnabelianGeometry.Foundations.Curves.Isotriviality.Generators

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

theorem exists_polynomial_roots_stable {F A : Type} [Field F] [Field A] (ι : F →+* A) (T : RingAut A) {x₀ y : F}
    (hT : T (ι x₀) = ι x₀)
    (hy : IsAlgebraic (Algebra.adjoin (⊥ : Subfield F) ({x₀} : Set F)) y) :
    ∃ q : Polynomial A, q ≠ 0 ∧ q.eval (ι y) = 0 ∧ ∀ z, q.eval z = 0 → q.eval (T z) = 0 := by
  set S₀ := Algebra.adjoin (⊥ : Subfield F) ({x₀} : Set F) with hS₀
  have hfix : ∀ a ∈ S₀, T (ι a) = ι a := by
    intro a ha
    let E := RingHom.eqLocusField ((T : A →+* A).comp ι) ι
    have hE : a ∈ E := by
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.1 hx]
        exact hT
      | algebraMap r => exact (bot_le : (⊥ : Subfield F) ≤ E) r.2
      | add x y _ _ hx hy => exact E.add_mem hx hy
      | mul x y _ _ hx hy => exact E.mul_mem hx hy
    exact hE
  obtain ⟨q, hq0, hq⟩ := hy
  let j : S₀ →+* A := ι.comp (algebraMap S₀ F)
  have hj : (T : A →+* A).comp j = j := RingHom.ext fun a => hfix a.1 a.2
  refine ⟨q.map j, (Polynomial.map_ne_zero_iff (f := j) (ι.injective.comp Subtype.val_injective)).2 hq0, ?_, ?_⟩
  · rw [Polynomial.eval_map]
    change Polynomial.eval₂ (ι.comp (algebraMap S₀ F)) (ι y) q = 0
    rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hq, map_zero]
  · intro z hz
    rw [Polynomial.eval_map] at hz ⊢
    rw [← hj]
    have := Polynomial.hom_eval₂ q j (T : A →+* A) z
    rw [hz, map_zero] at this
    exact this.symm

end PadicSections.G.Mv
