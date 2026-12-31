import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.AffineMaps

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone MumfordTateTateForms Setup Arena
universe u v
namespace Ca
variable {K : IntermediateField ℚ ℂ} {g : ℕ} {Δ : PolarisedTorusThetaData K g} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier (g + g) j}
  {s : ℕ} {gap : ℝ} {E : Big Δ Cr s gap} {A : Arith} {Ar : Arena A E.S}

variable (O : E.Eye) {Lk : Ar.Lk O.V} (Ls : SubLaws Lk)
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
  one_mem' := ⟨one_mem _, both_one O Ls p⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [both_mul O Ls a.1 b.1, a.2, b.2]⟩
  inv_mem' {h} a := ⟨inv_mem a.1, by
    have := both_mul O Ls a.1 (inv_mem a.1) p
    rw [mul_inv_cancel, both_one O Ls, a.2] at this
    exact this.symm⟩

end Ca
end HeightLimitLattices
