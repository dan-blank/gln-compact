import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.SemilinearAutomorphisms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Linearity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Theorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  {h : ℕ} {P : GaM M → Fin h → ℤ_[p]} {S : Finset (Place (Qb p) M)}
theorem form_add_mul (c c' : Fin h → ℂ_[p]) (s : ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (fun i => c i + s * c' i) a = form c a + s * form c' a := by
  simp only [form, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
omit [Algebra (RatFunc (Qb p)) M] in
theorem Ch_add_mul {c c' : Fin h → ℂ_[p]} {S'} (s : Qb p) (H : IsWeightOneUnramifiedHom p S c P) (H' : IsWeightOneUnramifiedHom p S' c' P) :
    IsWeightOneUnramifiedHom p S (fun i => c i + algebraMap (Qb p) ℂ_[p] s * c' i) P := by
  classical
  obtain ⟨h1, h2, B, hB⟩ := H
  obtain ⟨-, -, B', hB'⟩ := H'
  refine ⟨h1, h2, insert (algebraMap (Qb p) _ s) (B ∪ B'), fun σ τ o γ γ' e => ?_⟩
  have hs : σ s = s := (algebraMap (Qb p) (AlgebraicClosure M)).injective ((o.1 s).symm.trans (o.2 _ (by simp)))
  rw [form_add_mul, form_add_mul, hB σ τ ⟨o.1, fun z hz => o.2 z (by simp [hz])⟩ γ γ' e, hB' σ τ ⟨o.1, fun z hz => o.2 z (by simp [hz])⟩ γ γ' e]
  have h3 := CrossedProductTowers.OM.algebraMap_galois_apply_eq_smul σ s
  change _ = galoisExtendCompletion σ _ at h3
  change _ * galoisExtendCompletion σ _ + _ * (_ * galoisExtendCompletion σ _) = _ * galoisExtendCompletion σ _
  rw [map_add, map_mul, ← h3, hs]
  ring
theorem Fm_add_smul {c c' : Fin h → ℂ_[p]} {g g' : M} (s : Qb p) (H : HasAssociatedForm p c P g) (H' : HasAssociatedForm p c' P g') :
    HasAssociatedForm p (fun i => c i + algebraMap (Qb p) ℂ_[p] s * c' i) P (g + s • g') := by
  have := CrossedProductTowers.OM.logFormPullbackAt_add_mul s H H'
  rwa [IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M), ← map_mul, ← map_add, ← Algebra.smul_def] at this
end
end ProPGrothendieck.MetabelianQuotients
