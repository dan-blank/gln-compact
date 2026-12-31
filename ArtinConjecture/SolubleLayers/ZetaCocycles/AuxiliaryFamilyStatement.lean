import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci

noncomputable section

namespace ArtinSoluble.Z

open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor)

variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

structure Base.Fits (B : Base J.p) : Prop where
  ι : ∀ a : PadicAlgCl J.p, B.ι (J.iC a) = a
  E : B.E.toSubgroup = J.E.fixingSubgroup

def Form.IsUnitaryFormOf (π : Form) {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∃ pos cusp odd sph k inf, π = ⟨K, ⟨n, pos, φ, cusp⟩, 0, odd, sph, k, inf⟩

variable [ArtinGalois.Fam.CanP]

structure Family.IsClassicalPointFamily {B : Base J.p} {L : LimitField J.p} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (X : Family B L 𝓕.HeckeRingScalarExtension) : Prop where
  pts : X.pts = {y | 𝓕.ClW y}
  rank : X.N = J.p
  forms : ∀ y ∈ X.pts, ∃ χ x Fs, 𝓕.Ext x y ∧ 𝓕.Appr χ x Fs ∧ ∀ᶠ m in NatHyperfilter, (X.π y m).IsUnitaryFormOf (Fs m)
  old : ∀ y χ x φ, 𝓕.Cl χ x → 𝓕.Ext x y → ArtinGalois.Fam.IsOldFormLimitPoint χ (x.comp 𝓕.πT) φ →
    ∃ π : Form, π.IsUnitaryFormOf φ ∧ ∀ᶠ m in NatHyperfilter, π.IsConj 1 (X.π y m)
  level : ∀ (v : ℕ → QPlace) (w : ℕ → RamanujanSelberg.Pl D.K), (∀ m, (v m).ideal.under _ = (w m).asIdeal) →
    (Place.ofSeq J.p v ∉ X.S₀ ↔ ArtinGalois.Fam.Off D w) ∧
    (ArtinGalois.Fam.Off D w → X.H (Place.ofSeq J.p v) = (𝓕.FamilyHeckePolynomial w).map 𝓕.toW)

end ArtinSoluble.Z
