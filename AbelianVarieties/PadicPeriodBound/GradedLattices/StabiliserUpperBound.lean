import AbelianVarieties.PadicPeriodBound.GradedLattices.ShearsWithMultiplicity

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q Setup PeriodBoundGradedLattices.Arena HeightLimitLattices.Ca Tower.Sight
namespace Ca
variable {K : IntermediateField ℚ ℂ} {nn : ℕ} {Δ : Cusped K nn} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier nn j} {s : ℕ}
section
variable {E : Low Cr s} {Pl : Plain E.S}
def sh (E : Low Cr s) (i : Cr.ι) (b : Fin nn → ℤ) : E.S.IntegralAffineSequences := fun n => letterShear Cr (E.S.C n) i b
variable {A : Arith} {Ar : Arena A E.S} {V : Ar.Sight} {Lk : Ar.Lk V} (Ls : SubLaws Lk)
include Ls
theorem both_mul {h h'} (e : h ∈ E.S.BoundedTranslationShearSubgroup) (e' : h' ∈ E.S.BoundedTranslationShearSubgroup) (y) : both Lk (h * h') y = both Lk h' (both Lk h y) := by
  refine Eq.trans ?_ (Ls.mul _ _ _ _ (Ls.pol.1 _ e) (Ls.pol.1 _ e') y)
  unfold both
  congr 1
  · exact funext fun n => funext fun _ => map_mul (Units.map _) _ _
  · exact funext fun n => map_mul (Units.map _) _ _
theorem both_one (y) : both Lk 1 y = y := by
  refine Eq.trans ?_ (Ls.one y)
  unfold both
  congr 1
  · exact funext fun n => funext fun _ => map_one (Units.map _)
  · exact funext fun n => map_one (Units.map _)
def St (p : Lk.Y) : Subgroup E.S.IntegralAffineSequences where
  carrier := {h | h ∈ E.S.BoundedTranslationShearSubgroup ∧ both Lk h p = p}
  one_mem' := ⟨one_mem _, both_one Ls p⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [both_mul Ls a.1 b.1, a.2, b.2]⟩
  inv_mem' {h} a := ⟨inv_mem a.1, by
    have := both_mul Ls a.1 (inv_mem a.1) p
    rw [mul_inv_cancel, both_one Ls, a.2] at this
    exact this.symm⟩

end
end Ca
end PeriodBoundGradedLattices
