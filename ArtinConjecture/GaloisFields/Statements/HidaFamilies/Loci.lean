import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.DatumProperties
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base}

def Datum.SatisfiesStandingConditions (D : Datum B) : Prop := D.LevelSupportedAwayFromP ∧ D.Neat
section rings
variable (D : Datum B) (c : Coef B)
def Off (w : ℕ → RamanujanSelberg.Pl D.K) : Prop := ∀ᶠ n in NatHyperfilter₂, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n)
abbrev Coef.Br : Type := Obr (Oof B c.Ep)
abbrev Coef.WW : Type := ArtinGalois.Fam.WW (Oof B c.Ep)
def integersToCompletedUnramified : c.O →+* c.Br := ((algebraMap (Ql B.p) ℂ_[B.p]).comp (Oof B c.Ep).subtype).codRestrict _ fun o =>
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl ⟨o.1, o.2, rfl⟩))
def oW : c.O →+* c.WW := ((cstQ B.p).comp (Oof B c.Ep).subtype).codRestrict _ fun o =>
  ⟨fun _ => (integersToCompletedUnramified c o : ℂ_[B.p]), fun _ => (integersToCompletedUnramified c o).2, ArtinSoluble.Ultra.HasLim.const _⟩
abbrev SrW : Type := ArtinSoluble.Iwasawa c.WW (WeightGroup D × Dg D)
end rings

section vocab
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}
def SatAt (w : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ) (a : Multiset ℂ) : Prop := ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat w ψ a
def LiesOverWithResidueDegree (w' : RamanujanSelberg.Pl K') (w : RamanujanSelberg.Pl K) (f : ℕ) : Prop :=
  PlaceLiesAbove w' w ∧ Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ^ f
def IsCuspidalBaseChange₃ (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ) : Prop :=
  RamanujanSelberg.IsCuspForm φ ∧ RamanujanSelberg.IsCuspForm φ' ∧ ArtinGalois.Aut.Sph φ ∧ ArtinGalois.Aut.Sph φ' ∧
  ∀ᶠ w' in cofinite, ∀ w f a, LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w' φ' (a.map (· ^ f))
def PowRoots {R : Type} [CommRing R] (N f : ℕ) (P Q : R[X]) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (y : R →+* L), ∃ α : Fin N → L,
    P.map y = ∏ i, (1 - C (α i) * X) ∧ Q.map y = ∏ i, (1 - C (α i ^ f) * X)
def Reach (K K' : Fld) : Prop := Relation.ReflTransGen (fun A A' => ∃ e, ArtinGalois.Data.CycExt e A A') K K'
def IsCentralCharacterAvatar (B : Base) (φ : RamanujanSelberg.G K n → ℂ) (ρ : DworkFamily.St.Rep B.p 1) : Prop :=
  ∃ (φ1 : RamanujanSelberg.G K 1 → ℂ) (h : RamanujanSelberg.IsCuspForm φ1), (∀ z g, φ (RamanujanSelberg.blockScalarDiagonal n z * g) = φ1 (RamanujanSelberg.blockScalarDiagonal 1 z) * φ g) ∧
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, φ1, h⟩ ρ
def Polar (B : Base) (g : AbsGaloisRat) (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  (∀ᶠ w in cofinite, ∀ (P : Ideal Zb) (w' : RamanujanSelberg.Pl K) a, Lies P w → Lies (g • P) w' → RamanujanSelberg.Sat w φ a →
    RamanujanSelberg.Sat w' φ (a.map (·⁻¹))) ∧
  ∀ ρ, IsCentralCharacterAvatar B φ ρ → ∀ h ∈ Gal K, ρ ((g * h) ^ 2) = 1
end vocab
variable {D : Datum B} {c : Coef B}


end ArtinGalois.Fam
