import GaussianModel.ArthurParameters.SquareIntegrable.ClassMatrices
import GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Pullback
import GaussianModel.ArthurParameters.Tower.Main
import GaussianModel.Ramanujan.Laminations.Product.Main
import GaussianModel.Ramanujan.HardFields.Main

namespace ArthurParameters.Square

open RamanujanBound Variety Lift Average

theorem twists_eq_zero {k Γ M : Type} [Field k] [Group Γ] [AddCommGroup M] [Module ℂ M] {P : Variety k} [P.Projective] {π : P.Covering Γ}
    {ρ : Representation ℂ Γ M} {B : P.Params} {s} (e : Fin s ≃ B.τ) {ζ : π.Test ρ} (z : B.theta ζ = 0) : twists (fun v => B.deg (B.block (e v))) ζ = 0 := by
  let ψ := AddMonoidAlgebra.lift ℂ (Module.End ℂ (π.Test ρ)) P.G ⟨⟨fun g => Test.twist g.toAdd, Test.twist_zero⟩, Test.twist_add⟩
  have key (l : List P.Form) (ζ) (z : (l.map fun s => Test.chern s.deg).prod ζ = 0) : ψ (l.map fun s => 1 + .single s.deg (-1)).prod ζ = 0 := by
    induction l generalizing ζ with
    | nil => simpa using z
    | cons s l ih =>
      have c : Commute (Test.twist s.deg) (l.map fun s => (Test.chern s.deg : Module.End ℂ (π.Test ρ))).prod :=
        .list_prod_right _ _ (List.forall_mem_map.2 fun _ _ => LinearMap.ext (Test.twist_chern _ _))
      rw [List.map_cons, List.prod_cons, mul_comm, map_mul]
      exact ih _ (by simpa [ψ, add_neg_eq_zero] using! (Test.chern_eq_zero_iff.1 z).symm.trans congr($c.eq ζ))
  have := key B.forms ζ z
  rw [Params.forms, List.map_map, Finset.prod_map_toList, ← e.prod_comp] at this
  simpa only [Function.comp_apply, Finset.prod_one_add, AddMonoidAlgebra.prod_single, map_sum, ψ, AddMonoidAlgebra.lift_single, LinearMap.sum_apply,
    Finset.prod_const, Finset.powerset_univ] using! this

end ArthurParameters.Square
