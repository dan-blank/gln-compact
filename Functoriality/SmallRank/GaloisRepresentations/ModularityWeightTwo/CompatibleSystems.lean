import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open TotallyRealModularity.Se
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.StableLatticeIwasawa
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

theorem fin_over (p : ℕ) (hp : p ≠ 0) : {v : Pl F | (p : 𝓞 F) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
    simpa using hp
  refine (Ideal.finite_factors h0).subset fun v hv => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)

theorem relIndex_gal_eq_two {K : Fld} (hQ : EllipticTateModule.IsQuadraticExtensionFld k K) : (Gal K).relIndex (Gal k) = 2 := by
  obtain ⟨s, hs, hn⟩ := hQ.ne
  have hle : Gal K ≤ Gal k := Gal_anti hQ.le
  refine Subgroup.index_eq_two_iff.2 ⟨⟨s, hs⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  by_cases hb : (b : G) ∈ Gal K
  · exact Or.inr ⟨hb, fun c => hn (by simpa using mul_mem (inv_mem hb) c)⟩
  · exact Or.inl ⟨hQ.two _ b.2 _ hs hb hn, hb⟩

variable {l : ℕ} [Fact l.Prime]

end TotallyRealModularity.StableLatticeIwasawa
end
end
