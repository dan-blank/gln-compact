import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
import Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Functoriality.SmallRank.GaloisRepresentations.Adequacy.CocyclesModuloScalars
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation
namespace T
def SuppV : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Fintype ι] (Rv : ι → CompleteNoetherianLocalAlgebra E)
  (g : ℕ) R f x (h d : ℕ) φ ψ (J I : ∀ v, Ideal (Rv v).R) (e : ι → ℕ) (y : Pt R), FiniteDimensional ℚ_[l] E →
  IsCop Rv g R f x → Mod R h d φ ψ → g + ∑ v, e v ≤ h → loI f J ≤ RingHom.ker ψ → y ∈ V R (RingHom.ker ψ) →
  (∀ v (P : Ideal (Rv v).R), P.IsPrime → J v ≤ P → (l : (Rv v).R) ∉ P → y.comp (f v) ∈ V _ P →
    I v ≤ P ∨ quotientKrullDim _ (P ⊔ lam _) < e v) → (∀ v, quotientKrullDim (Rv v) (I v ⊔ lam _) ≤ e v) →
  (∀ v, y.comp (f v) ∈ V _ (I v)) ∧ ∀ y' : Pt R, (∀ v, IsGeometricallyIrreducibleSet _ (Comp _ (I v) (y.comp (f v))) ∧
    y'.comp (f v) ∈ Comp _ (I v) (y.comp (f v))) → y' ∈ V R (RingHom.ker ψ)
def SmoothUnramifiedPoint : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E)
  (ρ : Rep n R.R), TameTaylorWilesSystems.Away l k P → FiniteDimensional ℚ_[l] E → IsUniv E (loc k P) ρb R ρ → Unram k P ρb →
  ∃ I : Ideal R.R, quotientKrullDim R (I ⊔ lam R) ≤ (n ^ 2 : ℕ) ∧ IsGeometricallyIrreducibleSet R (V R I) ∧
    ∀ (y : Pt R) (σ : Rep n (Ol l)), IsPt (loc k P) ρ (y : R.R →+* Ql l) σ → Unram k P σ → y ∈ V R I ∧
      ∀ φ, IsFrob k P φ → (∀ α β, (gen σ φ⁻¹).val.charpoly.IsRoot α → (gen σ φ⁻¹).val.charpoly.IsRoot β →
        α ≠ (TameTaylorWilesSystems.residueFieldCard₃ k P : Ql l) * β) → ∀ 𝔭 : Ideal R.R, 𝔭.IsPrime → y ∈ V R 𝔭 → I ≤ 𝔭
def BfF : Prop := ∀ (l N : ℕ) (K : Fld), l.Prime → (∀ K', IsDefiniteUnitaryBaseField l N K → FieldTower₃ K K' → IsDefiniteUnitaryBaseField l N K') ∧
  (∀ N' ≤ N, IsDefiniteUnitaryBaseField l N K → IsDefiniteUnitaryBaseField l N' K) ∧ ∀ X : Fld, Fd K → FiniteDimensional ℚ X → GalOver (kp K) X →
    ∃ K', FieldTower₃ K K' ∧ LinearlyDisjointFromGalois (kp K) (kp K') X ∧ LinearlyDisjointFromGalois K K' X ∧ IsDefiniteUnitaryBaseField l N K' ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K'
def Tow : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K N : Fld) (R : Rep n (Ol l)) (B B' : Finset ℕ), Fd K →
  IsRep (Gal K) R → FiniteDimensional ℚ N → Disjoint B B' → ∃ K', FieldTower₃ K K' ∧ Fd K' ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl K' P ∧ loc K' P ≤ Gal N) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B' P → Spl K' P ∧ loc K P ≤ Gal K') ∧
    (Big K (red R) → Big K' (red R)) ∧ (Irr (Gal K) (red R) → Irr (Gal K') (red R))
def PotentiallyIwahoriLevel : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)), 0 < n → Fd K → π.Unitary →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin n)), FieldTower₃ K K' → π'.Unitary →
    IsWeakBaseChangeOf π π' → ∀ P : Ideal Zb, P.IsMaximal → loc K' P ≤ Gal N → HasIwahoriFixedVector π' P
end T
end AutomorphyLifting
end
end
