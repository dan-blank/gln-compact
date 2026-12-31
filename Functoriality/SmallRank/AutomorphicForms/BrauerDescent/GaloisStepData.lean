import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Functoriality.SmallRank.RepresentationTheory.BrauerInduction.NilpotentSubgroups
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
section

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

structure Br (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (D : Set (Ideal Zb)) where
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
  f : ∀ i, Cusp (E i) (Fin n)
  au : ∀ i, AutOver l n (E i) ι r D (f i)
  c : ∀ i, Gal (E i) →* ℂˣ
  cc : ∀ i (g : Gal (E i)) (g' : Gal L) (x : H i), (g : G) = g' → q g' = x → c i g = χ i x
  η : ∀ i, Hecke (E i)
  art : ∀ i, AutomorphicRepresentationsGL.IsArt (c i) (η i)
  A : I → Isob L
  un : ∀ i, AutomorphicTensorProduct.Unit (A i)
  wai : ∀ i, IsWeakAutomorphicInduction (le i) {cf ((f i).tw (η i)) pos} (A i)
attribute [instance] Br.gr Br.fin Br.ft Br.nf

section
variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}
  {D : Set (Ideal Zb)}
def Br.X (b : Br l n L Lp ι r D) : Isob L := ∑ i, (b.m i).toNat • b.A i
def Br.Y (b : Br l n L Lp ι r D) : Isob L := ∑ i, (-b.m i).toNat • b.A i
def Br.ip (b : Br l n L Lp ι r D) (i j : b.I) : ℂ :=
  (Nat.card b.Γ : ℂ)⁻¹ * ∑ᶠ γ : b.Γ, SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹
end

end DworkFamily.BrauerGaloisStep
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace DworkFamily.WeilCharacterSupport
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open Matrix
variable {l n : ℕ} [Fact l.Prime]
theorem roots_pow (A : Mat n ℂ) (k : ℕ) : (A ^ k).charpoly.roots = A.charpoly.roots.map (· ^ k) := by
  rw [GaloisRepresentationBasics.charpoly_pow₂ (charpoly_eq_polyOf_roots A) k, GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C]
end DworkFamily.WeilCharacterSupport
end
end
