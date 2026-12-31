import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open DworkFamily.X PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open DworkFamily (RamSpl)

structure BrauerDataAnyRank (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) where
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
  au : ∀ i, IsAutomorphicOfWeightAllRanks l n (E i) ι r μ (f i)
  c : ∀ i, Gal (E i) →* ℂˣ
  cc : ∀ i (g : Gal (E i)) (g' : Gal L) (x : H i), (g : G) = g' → q g' = x → c i g = χ i x
  η : ∀ i, Hecke (E i)
  art : ∀ i, AutomorphicRepresentationsGL.IsArt (c i) (η i)
  A : I → Isob L
  un : ∀ i, AutomorphicTensorProduct.Unit (A i)
  wai : ∀ i, IsWeakAutomorphicInduction (le i) {cf ((f i).tw (η i)) pos} (A i)
attribute [instance] BrauerDataAnyRank.gr BrauerDataAnyRank.fin BrauerDataAnyRank.ft BrauerDataAnyRank.nf

section
variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}
def BrauerDataAnyRank.X (b : BrauerDataAnyRank l n L Lp ι r μ) : Isob L := ∑ i, (b.m i).toNat • b.A i
def BrauerDataAnyRank.Y (b : BrauerDataAnyRank l n L Lp ι r μ) : Isob L := ∑ i, (-b.m i).toNat • b.A i
def BrauerDataAnyRank.ip (b : BrauerDataAnyRank l n L Lp ι r μ) (i j : b.I) : ℂ :=
  (Nat.card b.Γ : ℂ)⁻¹ * ∑ᶠ γ : b.Γ, SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹
end

end DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
