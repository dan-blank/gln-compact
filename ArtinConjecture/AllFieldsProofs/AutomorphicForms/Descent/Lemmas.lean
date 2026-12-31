import ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.MatchingRelations
import ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.Statement
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Desc
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField

def Match : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {n : ℕ} (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (S : RamanujanSelberg.RealIsobaricSum K) (ρ : Rep p n)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (Q : Ideal Zb) (u : RamanujanSelberg.Pl K),
    LocalCorrespondence.IsLocalLanglandsData a ε r → IsOne S → IsRep K ρ → Q.IsMaximal → u.asIdeal = Q.under (𝓞 K) → (p : Zb) ∉ Q →
    RegularReciprocity.St.UnrAt K Q ρ → FullAt ι r S ρ u → ∃ b, IsobaricHasSatakeParameter S u b ∧ FrobAt ι K ρ u b

def BCStep : Prop :=
  ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), IsTotallyComplexField F → (∃ e, e.Prime ∧ CycExt e F K) →
    ∀ Sd : RamanujanSelberg.RealIsobaricSum F, (∀ j, Sph (Sd.f j).φ) → ∃ S : RamanujanSelberg.RealIsobaricSum K, IsBaseChangeOfSum h Sd S

def Tower : Prop :=
  ∀ (F : Fld) [NumberField F] (m : ℕ) (t : ℕ → Fld) [NumberField (t m)] (h : F ≤ t m), IsTotallyComplexField F →
    Cyc F m t → ∀ Sd : RamanujanSelberg.RealIsobaricSum F, (∀ j, Sph (Sd.f j).φ) → ∃ S : RamanujanSelberg.RealIsobaricSum (t m), IsBaseChangeOfSum h Sd S

def Same : Prop :=
  ∀ (K : Fld) [NumberField K] (S S' : RamanujanSelberg.RealIsobaricSum K) (x x' : ℝ), Shift S x → Shift S' x' → (∀ j, Sph (S.f j).φ) →
    (∀ j, Sph (S'.f j).φ) → (∀ᶠ v in Filter.cofinite, ∀ a, IsobaricHasSatakeParameter S v a ↔ IsobaricHasSatakeParameter S' v a) →
    S.r = S'.r ∧ (∀ (r : LocalCorrespondence.Rec) (v : RamanujanSelberg.Pl K) (k : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) k), IsobaricHasFiniteParameter r v S V ↔ IsobaricHasFiniteParameter r v S' V) ∧
    (∀ (w : InfinitePlace K) (hw : w.IsComplex) (P : Multiset (ℤ × ℂ)), IsobaricHasComplexParameter w hw S P ↔ IsobaricHasComplexParameter w hw S' P) ∧
    ∀ v : RamanujanSelberg.Pl K, (∀ j, NoMon v (S.f j).φ) ↔ (∀ j, NoMon v (S'.f j).φ)

def One : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {n : ℕ} (ι : Ql p ≃+* ℂ) (F : Fld) [NumberField F] (S0 : Finset ℕ) (ρ : Rep p n)
    (P : InfinitePlace F → Multiset (ℤ × ℂ)) (Sd : RamanujanSelberg.RealIsobaricSum F) (m : ℕ) (t : ℕ → Fld),
    IsTotallyComplexField F → IsRep F ρ → p ∈ S0 → (∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q ρ) →
    MatchOff ι F S0 ρ Sd → Cyc F m t → Carries ι F (t m) ρ P → IsOne Sd

def Trace : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {n : ℕ} (ι : Ql p ≃+* ℂ) (F : Fld) [NumberField F] (S0 : Finset ℕ) (ρ : Rep p n)
    (P : InfinitePlace F → Multiset (ℤ × ℂ)) (Sd : RamanujanSelberg.RealIsobaricSum F) (m : ℕ) (t : ℕ → Fld),
    IsTotallyComplexField F → IsRep F ρ → p ∈ S0 → (∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q ρ) →
    IsOne Sd → MatchOff ι F S0 ρ Sd → Cyc F m t → Carries ι F (t m) ρ P →
    ∀ (v : RamanujanSelberg.Pl F) (i : Qb →+* (LocalCorrespondence.lf v).Kb) (w : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.Over v i → g ∈ Gal (t m) →
    RegularReciprocity.St.IsWeilGroupImage i w g → ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n, IsobaricHasFiniteParameter r v Sd V →
      ((p : 𝓞 F) ∉ v.asIdeal → ι (ρ g).val.trace = V.tr w) ∧
      ((p : 𝓞 F) ∈ v.asIdeal → ∀ (j : Qb →+* Ql p) (Q : Ideal Zb), RegularReciprocity.St.InduceSamePrime i j Q →
        ∀ rr N, PadicHodge.IsWeilDeligneRepOf (localGaloisSubgroup j F Q) (pullbackToLocalGalois j ρ) rr N → ∀ γ ∈ localGaloisSubgroup j F Q, RegularReciprocity.St.IsWeilGroupImage i w (res j γ) →
          ι (rr γ).trace = V.tr w)

def DegZero : Prop :=
  ∀ {G : Type} [Group G] (deg : G →* Multiplicative ℤ) {k k' : ℕ}
    (R : G →* Matrix (Fin k) (Fin k) ℂ) (R' : G →* Matrix (Fin k') (Fin k') ℂ), Function.Surjective deg →
    (∀ g, Multiplicative.toAdd (deg g) ≠ 0 → (R g).trace = (R' g).trace) → ∀ g, (R g).trace = (R' g).trace

def Weight : Prop :=
  ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (Sd : RamanujanSelberg.RealIsobaricSum F) (S : RamanujanSelberg.RealIsobaricSum K)
    (P : InfinitePlace F → Multiset (ℤ × ℂ)), IsTotallyComplexField F → IsOne Sd → IsBaseChangeOfSum h Sd S → WtUp h S P → WtAt Sd P

def Main : Prop := ∀ (p : ℕ) [Fact p.Prime], Target p

end ThetaMeasures.Desc
