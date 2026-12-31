import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TranscendenceExchange

open Polynomial

theorem mem_range_of_alg {Kb Ω : Type} [Field Kb] [IsAlgClosed Kb] [Field Ω] [Algebra Kb Ω] {x : Ω}
    (h : IsAlgebraic Kb x) : x ∈ (algebraMap Kb Ω).range :=
  minpoly.mem_range_of_degree_eq_one Kb x
    (IsAlgClosed.degree_eq_one_of_irreducible Kb (minpoly.irreducible h.isIntegral))

theorem exch {Kb Ω : Type} [Field Kb] [Field Ω] [Algebra Kb Ω] (xh y : Ω) (hy : Transcendental Kb y)
    (hyx : IsAlgebraic (Algebra.adjoin Kb {xh}) y) : IsAlgebraic (Algebra.adjoin Kb {y}) xh := by
  by_contra h
  have hx : AlgebraicIndependent Kb (fun _ : Unit => y) := algebraicIndependent_unique_type_iff.mpr hy
  have hr : ∀ z : Ω, Set.range (fun _ : Unit => z) = {z} := fun z => Set.range_const
  have ht : Transcendental (Algebra.adjoin Kb (Set.range (fun _ : Unit => y))) xh := by
    rw [hr]; exact h
  have h2 := (hx.option_iff_transcendental xh).mpr ht
  let e : Option Unit → Option Unit := fun o => match o with | none => some () | some _ => none
  have he : Function.Injective e := by
    intro a b hab
    rcases a with _ | ⟨⟨⟩⟩ <;> rcases b with _ | ⟨⟨⟩⟩ <;> simp_all [e]
  have h3 := h2.comp e he
  have hf : ((fun o : Option Unit => o.elim xh (fun _ : Unit => y)) ∘ e) =
      (fun o : Option Unit => o.elim y (fun _ : Unit => xh)) := by
    funext o; rcases o with _ | ⟨⟨⟩⟩ <;> rfl
  rw [hf] at h3
  have h4 := (AlgebraicIndependent.option_iff.mp h3).2
  rw [hr] at h4
  exact h4 hyx

end TranscendenceExchange
end G
end PadicSections
