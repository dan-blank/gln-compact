import Functoriality.SmallRank.RealGroups.LanglandsClassification.BadulescuRenardStatement
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
section
open NumberField Matrix Filter Topology
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalHarmonicAnalysis SymmetricPowerDeduction.Loc
structure EssentiallyCuspidalLeviDatum (K : Type) [Field K] [NumberField K] (n : ℕ) where
  β : SymplecticTransfer.Blocks n
  m : Fin β.r → ℕ
  o : ∀ i, Fin (m i) ≃o β.B i
  ρ : ∀ i, Cusp K (Fin (m i))
  un : ∀ i, (ρ i).Unitary
  a : Fin β.r → ℝ
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def EssentiallyCuspidalLeviDatum.f (x : EssentiallyCuspidalLeviDatum K n) (i) : Cusp K (Fin (x.m i)) := (x.ρ i).twAbs (x.a i)
def EssentiallyCuspidalLeviDatum.IsUnramifiedSubquotient (x : EssentiallyCuspidalLeviDatum K n) (v : AdelicSymplecticBasics.Pl K) (τ : Rp (GLv (Fin n) v)) : Prop := τ.Good ∧ τ.Sph ∧
  IsSubquotientRep (ParabolicInducedSpace x.β (fun i => reidx (x.o i).symm.toEquiv ((x.f i).loc v)) 0) τ
end
def CuspidalSupportUniqueness : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x y : EssentiallyCuspidalLeviDatum K n) (V : Finset (AdelicSymplecticBasics.Pl K)),
  0 < n → (∀ v ∉ V, (∀ i, ((x.f i).loc v).Sph) ∧ (∀ i, ((y.f i).loc v).Sph) ∧
    ∀ τ τ', x.IsUnramifiedSubquotient v τ → y.IsUnramifiedSubquotient v τ' → IsIsomorphicRep τ τ') →
  ∃ e : Fin x.β.r ≃ Fin y.β.r, ∀ i, ∃ h : y.m (e i) = x.m i, CuspIsometricEquivalent (x.f i) (h ▸ y.f (e i))
def AreRankinSelbergLocalFactors {K : SymmetricPowerDeduction.TotallyRealSubfield} {n m : ℕ} (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) (P Pd : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → Polynomial ℂ)
    (ε : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → ℂ → ℂ) : Prop := ∀ v, HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (psi (pt K v)) (P v) (Pd v) (ε v)
def RankinSelbergBoundedInStrips : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n m : ℕ) (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) P Pd ε (L : ℂ → ℂ),
  0 < n → 0 < m → Cen π.1 0 → Cen π'.1 0 → AreRankinSelbergLocalFactors π π' P Pd ε → Differentiable ℂ L → Cont P (tR π π') 1 L →
  ∀ a b : ℝ, ∃ e > (0 : ℝ), ∃ C : ℝ, ∀ s : ℂ, e ≤ |s.im| → a ≤ s.re → s.re ≤ b → ‖s * (s - 1) * L s‖ ≤ C
end AutomorphicRepresentationsGL
end
end
section
open NumberField
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalHarmonicAnalysis
structure CyclicExtensionNormCharacter (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) (σ : k' ≃+* k') (η : Hecke k) : Prop where
  le : k ≤ k'
  fix : ∀ a : k', σ a = a ↔ (a : Qb) ∈ k
  ord : orderOf σ = d
  ker : ∀ a, η.χ a = 1 ↔ ∃ u, ∃ b ∈ NmI k k', a = WeilDeligneTheory.principalIdele₄ k u * b
end AutomorphicRepresentationsGL
end
end
