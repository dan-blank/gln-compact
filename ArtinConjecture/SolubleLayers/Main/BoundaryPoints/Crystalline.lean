import ArtinConjecture.SolubleLayers.PadicPeriods.Criterion
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
noncomputable section
namespace ArtinSoluble.Main.CrystallineBoundaryPoints
open PadicHodge (Γ Qp LRep Crys)
open P (IsCrys ofMatrix)
open Module Matrix TensorProduct
variable {p : ℕ} [Fact p.Prime] {H H' : Subgroup (Γ p)}

section
variable {U V : Type} [AddCommGroup U] [Module (Qp p) U] [AddCommGroup V] [Module (Qp p) V]
  {ρ : Γ p → End (Qp p) U} {ρ' : Γ p → End (Qp p) V}

theorem crys_basis (h : IsCrys H ρ) (f : V →ₗ[Qp p] U) (hf : Function.Injective f) (e : ∀ g ∈ H, ∀ v, ρ g (f v) = f (ρ' g v))
    {m : ℕ} (b' : Basis (Fin m) (Qp p) V) : ∃ τ : LRep p m, (∀ g ∈ H, (τ g).val = LinearMap.toMatrix b' b' (ρ' g)) ∧ Crys H τ := by
  obtain ⟨n, σ, ⟨b, hb⟩, hc⟩ := h
  have := Module.Finite.of_basis b'
  have u : ∀ g ∈ H, IsUnit (LinearMap.toMatrix b' b' (ρ' g)) := fun g hg => by
    have i := ((End.isUnit_iff _).1 ((LinearMap.isUnit_toMatrix_iff b).1 (hb g hg ▸ (σ g).isUnit))).1
    rw [LinearMap.isUnit_toMatrix_iff, LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
    exact fun x y k => hf (i (by rw [e g hg, e g hg, k]))
  choose! τ hτ using u
  obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  refine ⟨τ, hτ, (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (S := Set.univ) (show LinearMap.toMatrix b b' l * LinearMap.toMatrix b' b f = 1 from ?_)
    (fun g hg => ?_) ⟨hc, fun _ _ _ => trivial⟩).1⟩
  · rw [← LinearMap.toMatrix_comp, hl, LinearMap.toMatrix_id]
  · rw [hb g hg, hτ g hg, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    exact congrArg _ (LinearMap.ext (e g hg))

end

variable {E A : Type} [Field E] [CommRing A] [Algebra E A] [Module.Finite E A] [IsLocalRing A]

end ArtinSoluble.Main.CrystallineBoundaryPoints
