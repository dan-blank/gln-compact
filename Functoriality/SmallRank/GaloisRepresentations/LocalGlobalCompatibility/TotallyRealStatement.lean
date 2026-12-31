import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TrivialMonodromy
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
def LocalParameterFromTraces : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) (φ : Par x),
  IsRep (Gal x.k) r → (l : Zb) ∉ x.P → SymmetricPowerDeduction.Loc.parameterDim φ = m → NoN φ →
  (∀ g ∈ x.W, deg x.k x.P g < 0 → ι (gen r g).val.trace = chP x φ g) →
  (∃ K : Fld, FiniteDimensional ℚ K ∧ ∀ σ ∈ LocalInertiaGroup x.k x.P, σ ∈ Gal K → gen r σ = 1) →
  wdPar x ι (fun g => (gen r g).val) = φ
def WeilDeligneTraceCharacter : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)),
  IsRep (Gal x.k) r → (l : Zb) ∉ x.P → NoN (wdPar x ι fun g => (gen r g).val) →
  ∀ g ∈ x.W, ι (gen r g).val.trace = chP x (wdPar x ι fun g => (gen r g).val) g
def TrivialMonodromyPotentiallyUnramified : Prop := ∀ (x : Pt) (φ : Par x), NoN φ → ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver x.k N ∧
  ∀ y : Pt, y.P = x.P → x.k ≤ y.k → Ine x.P ⊓ Gal y.k ≤ Gal N → SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP x y 1 φ)
def LocalParameterDimension : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal), 0 < m → SymmetricPowerDeduction.Loc.parameterDim (π.normalizedTwistParameter P hP) = m
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
variable {m : ℕ}
def BCc (π : AutomorphicRepresentationsGL.FC m) : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K], π.k ≤ K →
  ∃ τK : AutomorphicRepresentationsGL.Cusp K (Fin m), τK.IsRegularAlgebraicConjSelfDual ∧ PolarisedDeformation.IsWeakBaseChangeOf π.π τK ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal),
    AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τK =
      AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π)
def ExistsCMFieldWithFrobenius : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (P : Ideal Zb) (g : G) (N : Fld) (d : ℕ), P.IsMaximal →
  g ∈ Gal k → (∀ x : Zb, g • x - x ^ (GaloisComparison.qq k P ^ d) ∈ P) → FiniteDimensional ℚ N → GalOver k N → 0 < d →
  ∃ (K : Fld) (_ : NumberField K), k ≤ K ∧ IsCMField K ∧ IsFrob K P g ∧ Ine P ⊓ Gal K ≤ Gal N
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
