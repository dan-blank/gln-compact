import Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.FrobeniusTraces
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareIsobaric
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory NumberField SymmetricPowerDeduction.AutomorphicData Filter AutomorphicRepresentationsGL AutomorphicRepresentationsGL.CM IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Arc
variable {K : Fld} [NumberField K] [IsCMField K] {n : ℕ}
theorem central_exponent_zero_of_RACSDC {π : Cusp K (Fin n)} (h : π.IsRegularAlgebraicConjSelfDual) : Cen π.1 0 := by
  obtain ⟨s, hs⟩ := π.2.1
  have h1 : Cen (π.cj (IsCMField.complexConj K).toRingEquiv).1 s := fun φ hφ t g => by
    rw [ArthurClozelStrongLifting.cusp_conj_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, hs ψ hψ]
  have := π.dual.cen_unique (h.2 ▸ h1) (π.cen_dual hs)
  rwa [show s = 0 by linear_combination this / 2] at hs
theorem small_real {E : SymmetricPowerDeduction.TotallyRealSubfield} (hE : AutomorphicRepresentationsGL.Exp) {N : ℕ} (ρ : Cusp E.K (Fin N)) (hN : 0 < N) (u : ρ.Unitary) (φ) :
    ∀ a ∈ ρ.parameterAtEmbedding φ, |a.2.re| < 1 / 2 := fun a ha => by
  have r := E.tr.isReal (InfinitePlace.mk φ)
  rw [Cusp.parameterAtEmbedding, dif_pos r] at ha
  obtain ⟨b, hb, ha⟩ := Multiset.mem_bind.1 ha
  have := (hE E ⟨⟨N, ρ⟩, hN, u⟩ (.inr (InfinitePlace.mk φ))).1 b hb
  obtain ⟨c | c, x⟩ := b
  · rw [Multiset.mem_singleton.1 ha]; simpa using this
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simpa using this
theorem small (X : Ctx) (π : Cusp K (Fin n)) (hN : 0 < n) (u : π.Unitary) (φ) :
    ∀ a ∈ π.parameterAtEmbedding φ, |a.2.re| < 1 / 2 := by
  obtain ⟨E, le, i, -⟩ := exists_plus K
  obtain ⟨s, σ, η, C⟩ := CM.cyc_two X.cyc le i
  have A := X.G.ac _ _ 2 s σ η C Nat.prime_two
  by_cases e : π.cj σ = π
  · obtain ⟨ρ, S⟩ := (A.2.1 n π hN e).1
    rw [S.2.1]
    exact small_real X.G.exp ρ hN (ArthurClozelStrongLifting.unitary_of_isStrongBaseChange X.K X.B X.G.loc.ht X.W hN S u) _
  · obtain ⟨ρ, S, t⟩ := A.2.2 n π hN e
    have p : 0 < n * 2 := by omega
    refine fun a ha => small_real X.G.exp ρ p (unitary_of_isStrongAutomorphicInduction X C p hN S u) (φ.comp (incl C.le)) a ?_
    rw [S.2.1]
    exact Multiset.mem_sum.2 ⟨0, by simp, ha⟩
end UnitaryTraceComparison.Arc
end
end
