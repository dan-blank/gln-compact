import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.BoundedHolomorphicRing
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Plucker
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.LinesChart
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.SpreadingIdentities
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.IntegralForms
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.AuxiliaryPrimes
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ : Z.Twist K} {σ : Type} [Fintype σ] {γ : Z.Coords K σ} {U : Set (Place p)} {fr : Frame t K} {i : Fin fr.n}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]
open Iwasawa Loc IsLocalRing System

theorem exists_algebraic_evaluation (hT : IsLevel K T) (pt : IsPt T χ) : ∃ y : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →ₐ[ℤ_[p]] Qp p, (∀ x, emb (y x) = ev T ℤ_[p] χ x) ∧
    ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ x, y x ∈ E := by
  have := zpFinite hT
  obtain ⟨ν, hν⟩ := PointsOnArcs.descend pt
  obtain ⟨s, d⟩ := IsFiniteZpModule.fg (G := Cl K.toSubgroup T)
  obtain ⟨E, fin, h⟩ : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ (Set.range fun g : s => (ν g).1) ⊆ E :=
    ⟨.adjoin _ (Set.range fun g : s => (ν g).1), IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, IntermediateField.subset_adjoin _ _⟩
  have mem (g) : (ν g).1 ∈ E := by
    have : FiniteDimensional ℚ_[p] E.toSubmodule := fin
    refine d.induction (P := fun g => (ν g).1 ∈ E) (fun g m => ?_) (E.toSubmodule.closed_of_finiteDimensional.preimage (Units.continuous_val.comp ν.continuous)) g
    exact Subgroup.closure_induction (fun g m => h ⟨⟨g, m⟩, rfl⟩) (by simp) (fun _ _ _ _ a b => by simpa using mul_mem a b) (by simp) m
  obtain ⟨f, hf, m, -⟩ := PointsOnArcs.exists_pt_mem ℤ_[p] ν (Quot.ind fun g => (congrArg (‖·.1 - 1‖) (hν g)).trans_lt (pt.pro g))
  obtain rfl := pt.eq_ev hT f fun g => by simp [hf, up, hν]
  choose y my e using show ∀ x, ∃ y ∈ E, emb y = ev T ℤ_[p] χ x from
    m ((E.toSubalgebra.restrictScalars ℤ_[p]).map ⟨emb, fun _ => rfl⟩) fun g => ⟨_, mem g, rfl⟩
  exact ⟨⟨.mk' ⟨⟨y, emb.injective (by simp [e])⟩, fun _ _ => emb.injective (by simp [e])⟩ fun _ _ => emb.injective (by simp [e]),
    fun a => emb.injective ((e _).trans (AlgHom.commutes _ a))⟩, e, E, fin, my⟩

variable (T χ) in
open Classical in
def evalAlgebraic : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →ₐ[ℤ_[p]] Qp p :=
  if h : IsLevel K T ∧ IsPt T χ then (exists_algebraic_evaluation h.1 h.2).choose else (Algebra.ofId _ _).comp (aug _ _)

end ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
