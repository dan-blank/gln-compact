import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.X.AttachedPairOverSubgroup
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open DworkFamily (RamSpl)

structure GaloisDescentBrauerData (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) where
  pos : 0 < n
  Γ : Type
  [gr : Group Γ]
  [fin : Finite Γ]
  q : Gal L →* Γ
  sur : Function.Surjective q
  ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)
  I : Type
  [ft : Fintype I]
  m : I → ℤ
  H : I → Subgroup Γ
  χ : ∀ i, H i →* ℂˣ
  nil : ∀ i, Group.IsNilpotent (H i)
  bra : ∀ g, ∑ i, (m i : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g = 1
  E : I → Fld
  [nf : ∀ i, NumberField (E i)]
  le : ∀ i, L ≤ E i
  sub : ∀ i (g : Gal L), (g : G) ∈ Gal (E i) ↔ q g ∈ H i
  fd : ∀ i, Fd (E i)
  f : ∀ i, Cusp (E i) (Fin n)
  au : ∀ i, IsAutomorphicOfWeight l n (E i) ι r μ (f i)
  c : ∀ i, Gal (E i) →* ℂˣ
  cc : ∀ i (g : Gal (E i)) (g' : Gal L) (x : H i), (g : G) = g' → q g' = x → c i g = χ i x
  η : ∀ i, Hecke (E i)
  art : ∀ i, AutomorphicRepresentationsGL.IsArt (c i) (η i)
  A : I → Isob L
  un : ∀ i, AutomorphicTensorProduct.Unit (A i)
  wai : ∀ i, IsWeakAutomorphicInduction (le i) {cf ((f i).tw (η i)) pos} (A i)
attribute [instance] GaloisDescentBrauerData.gr GaloisDescentBrauerData.fin GaloisDescentBrauerData.ft GaloisDescentBrauerData.nf

section
variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}
def GaloisDescentBrauerData.X (b : GaloisDescentBrauerData l n L Lp ι r μ) : Isob L := ∑ i, (b.m i).toNat • b.A i
def GaloisDescentBrauerData.Y (b : GaloisDescentBrauerData l n L Lp ι r μ) : Isob L := ∑ i, (-b.m i).toNat • b.A i
end

end DworkFamily.X.AttachedPairOverSubgroup
