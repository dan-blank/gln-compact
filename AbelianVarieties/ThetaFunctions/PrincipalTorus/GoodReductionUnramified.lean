import AbelianVarieties.ThetaFunctions.Ramification.PrimeOfPlace
import AbelianVarieties.ThetaFunctions.Uniformization.VarietyComparison
import AbelianVarieties.ThetaFunctions.PrincipalTorus.Defs

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M L : Fld} [NumberField K] [NumberField M] [NumberField L] {A : AbVar K} {e : Qb →+* ℂ}
  {ε : ℚ → Qb} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)}

theorem fix_quot {G C : Type} [Group G] [AddCommGroup C] (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne', k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q => Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

end ThetaUniformization.UniformizationLemmas

end
