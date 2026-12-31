import Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements
noncomputable section
namespace TotallyRealModularity.G.FontaineMazurStatements
variable {p : ℕ} [Fact p.Prime]
def HasLargeImageOverPrimeField (F : Fld) (rb : AbsGaloisRat → GL (Fin 2) (ladicResidueField p)) : Prop := ∃ Y : GL (Fin 2) (ladicResidueField p),
  (∀ g ∈ Gal F, ∀ i j, (Y⁻¹ * rb g * Y).val i j ∈ (⊥ : Subfield (ladicResidueField p))) ∧
  ∀ s : GL (Fin 2) (ladicResidueField p), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (ladicResidueField p))) → ∃ g ∈ Gal F, Y⁻¹ * rb g * Y = s
def Modular (u : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (ρ : Rep p 2) : Prop :=
  ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧ (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {(u : ℂ) / 2, -(u : ℂ) / 2}) ∧
    ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 F) →
      ∃ a : Multiset ℂ, RamanujanSelberg.Sat v φ a ∧ ∀ s, IsFrob F P s → (ρ s⁻¹).val.charpoly.map ι.toRingHom =
        (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ u * z)).prod
end TotallyRealModularity.G.FontaineMazurStatements
