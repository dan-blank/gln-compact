import ArtinConjecture.GaloisFields.Statements.GaloisFamilies.SelmerClasses
import ArtinConjecture.GaloisFields.Statements.GaloisFamilies.LimitFieldTheorems
import ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
variable {p : ℕ} [Fact p.Prime]
abbrev ClassModTorsion (K : LimitField p) (S : Set (Place p)) : Type := Cl K.toSubgroup S ⧸ CommGroup.torsion (Cl K.toSubgroup S)
def galoisToClassQuotient (K : LimitField p) (S : Set (Place p)) : K.toSubgroup →* ClassModTorsion K S :=
  (QuotientGroup.mk' _).comp (toCl K.toSubgroup S).toMonoidHom
structure Modulus (D₀ D : Setting p) {ι₀ ι₁ : Type} (Q : ι₀ → Marked p) (ψ : ι₁ → 𝔾 p) where
  S : Set (Place p)
  good : D.IsGoodModulus S
  n : ℕ
  e : ClassModTorsion D.K S ≃ₜ* Multiplicative (ι₀ ⊕ ι₁ ⊕ Fin n → ℤ_[p])
  e₀ : ∀ i, e (galoisToClassQuotient D.K S (Lines.inK D.K (Q i).φ)) = .ofAdd (Pi.single (.inl i) 1)
  e₁ : ∀ i, e (galoisToClassQuotient D.K S (Lines.inK D.K (ψ i))) = .ofAdd (Pi.single (.inr (.inl i)) 1)
structure AuxiliaryPlaceHypotheses (D₀ D : Setting p) {ι₀ ι₁ : Type} [Fintype ι₀] (Q : ι₀ → Marked p) (v : ι₁ → Place p) (ψ : ι₁ → 𝔾 p) : Prop where
  card : Fintype.card ι₀ = 1 ∨ Fintype.card ι₀ = 2
  spl : ∀ i, Spl D₀ (Q i).w
  new : New D.K ∅ Q
  tame : ∀ i, Tame (v i)
  frob : ∀ i, (v i).IsFrob D.K (ψ i)
  inj : ∀ i k, ∀ g ∈ D.K, g • Sum.elim (fun i => (Q i).w) v i = Sum.elim (fun i => (Q i).w) v k → i = k
end ArtinGalois.ReciprocityTheoremAssembly
