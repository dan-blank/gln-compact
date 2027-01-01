import ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import ArtinConjecture.GaloisFields.Statements.MainTheorems.ExactToClassical
import Functoriality.SmallRank.Statements.CuspForms.Defs
set_option autoImplicit false
open scoped NumberField Matrix Classical
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
def Rel {k : Type} [Field k] [NumberField k] {n : ℕ} (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (φ : RamanujanSelberg.G k n → ℂ) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) : Prop :=
  (∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, (fun g => ψ (e.symm g)) ∈ π.1) ∧ ∀ ψ ∈ π.fin, (fun g => ψ (e g)) ∈ ArtinGalois.Aut.SatakeSpan φ
def ToCusp : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n), 0 < n → RamanujanSelberg.IsAdelicModelComparison e →
  (∀ φ, RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin n), π.Unitary ∧ Rel e φ π) ∧
  ∀ π : AutomorphicRepresentationsGL.Cusp k (Fin n), π.Unitary → ∀ ψ ∈ π.fin, ψ ≠ 0 →
    RamanujanSelberg.IsCuspForm (fun g => ψ (e g)) ∧ ArtinGalois.Aut.Sph (fun g => ψ (e g)) ∧ Rel e (fun g => ψ (e g)) π
def AutomorphicFormsCorrespondence : Prop := LocalCorrespondence.LLC ∧ ArtinGalois.TopN.LocExists ∧ ArtinGalois.TopN.LocUnique ∧ ArtinGalois.TopN.SatRec ∧ ToCusp
def RecLoc : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ) (v : RamanujanSelberg.Pl F), 0 < n → RamanujanSelberg.IsCuspForm φ →
  ArtinGalois.Aut.Sph φ → ((ArtinGalois.Aut.Unr v φ ∨ ArtinGalois.Aut.IsSupercuspidalAt v φ) → ArtinGalois.Aut.NoMon v φ) ∧
    ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V → (V.Unr → ArtinGalois.Aut.Unr v φ) ∧ (V.Irr ↔ ArtinGalois.Aut.IsSupercuspidalAt v φ)
def EllipticIsSupercuspidal : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (e : ℕ) (w : RamanujanSelberg.Pl k), ArtinGalois.Aut.Sph f.φ →
  ArtinGalois.FieldTowers.Elliptic e w f → ArtinGalois.Aut.IsSupercuspidalAt w f.φ
def UnramifiedSatakeCompatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form F) (ρ : Rep p f.n)
  (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ), ArtinGalois.Aut.Belongs ι f ρ → P.IsMaximal → v.asIdeal = P.under (𝓞 F) → SatOf v f.φ a →
  ((p : Zb) ∉ P → RegularReciprocity.St.UnrAt F P ρ ∧ RegularReciprocity.St.MatchAt ι ((f.n : ℤ) - 1) ρ P v a) ∧
  ∀ j : Qb →+* Ql p, (p : Zb) ∈ P → Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ ∃ rw, PadicHodge.IsWeilDeligneRepOf (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) rw 0 ∧
    ∀ γ ∈ localGaloisSubgroup j F P, ∀ m, PadicHodge.Deg γ 0 m → p ^ m = qN F P →
      (rw γ).charpoly = ((a.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom
def EllipticSupercuspidalOfDictionary : Prop := AutomorphicFormsCorrespondence → ArtinGalois.EllipticPrimeRank.E1 → EllipticIsSupercuspidal
def SatakeCompatibilityOfDictionary : Prop := AutomorphicFormsCorrespondence → UnramifiedSatakeCompatibility
end ArtinGalois.AutomorphyLiftingGlobalData
