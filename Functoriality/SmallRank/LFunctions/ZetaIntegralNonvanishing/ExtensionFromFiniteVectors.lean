import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.GenuineFunction
import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.ComplexMeasures
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
  {m : SymplecticMeasureData F S0 n} {σ : Submodule ℂ (GA F S0 n → ℂ)}
theorem open_of {A B : Type} [Group A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] {φ φ' : A × B → ℂ}
    (h : IsOpen {h : B | rt (1, h) φ = φ}) (e : ∀ h : B, rt (1, h) φ = φ → rt (1, h) φ' = φ') :
    IsOpen {h : B | rt (1, h) φ' = φ'} :=
  Subgroup.isOpen_mono (H₁ := (stab φ).comap (MonoidHom.inr A B)) (H₂ := (stab φ').comap (MonoidHom.inr A B)) e h
instance haarFinitenessSemilocal : SFinite (haarAny (SAdicSymplecticGroup F S0 n)) := by
  have : (haarAny (SAdicSymplecticGroup F S0 n)).IsHaarMeasure := haarAny_haar
  have : SigmaCompactSpace (SAdicSymplecticGroup F S0 n) := inferInstance
  have : SigmaFinite (haarAny (SAdicSymplecticGroup F S0 n)) := Measure.IsHaarMeasure.sigmaFinite _
  infer_instance
def jK (S0 : Finset (Pl F)) (n : ℕ) : SemilocalMaximalCompact₂ S0 n →* GA F S0 n := (MonoidHom.inl _ _).comp (SemilocalMaximalCompact₂ S0 n).subtype
def Bd (σ : Submodule ℂ (GA F S0 n → ℂ)) (φ : GA F S0 n → ℂ) : Prop :=
  φ ∈ σ ∧ (∃ C, ∀ g, ‖φ g‖ ≤ C) ∧ IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ = φ}
theorem Bd.rt (hσ : IsCusp m σ) {φ} (h : Bd σ φ) (g : SAdicSymplecticGroup F S0 n) : Bd σ (rt (g, 1) φ) := by
  refine ⟨hσ.1.2.1 _ _ h.1, h.2.1.imp fun _ h _ => h _, open_of h.2.2 fun x hx => ?_⟩
  funext y
  have := congrFun hx (y * (g, 1))
  simp only [SymplecticTransfer.rt] at this ⊢
  rw [← this]; congr 1; ext <;> simp
theorem Bd.cont (hσ : IsCusp m σ) {φ} (h : Bd σ φ) : Continuous φ := (hσ.1.1 h.1).1
end SymplecticTransfer.E5
