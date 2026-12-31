import Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Conditional
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.ExactUnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer UnitaryLift UnitaryConverseTheorem.V UnitaryWhittaker.ShiftedNonvanishingConditional
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter k}

theorem exists_lift2X_lift3 (hE : TEntX) (h3 : TLift3) (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (l : AutomorphicTensorProduct.ArithProgressionWeights k) (hl : ∀ φ, 1 ≤ l.st φ) (hn : 1 ≤ n)
    (hu : Unr k) (hψ : ∀ w, ψ.loc w = AutomorphicTensorProduct.ψv w) (m : BorelRadicalQuotientMeasure k n) (σ0 : Sigma0 ψ n κ) (hS1 : σ0.S1 = T.S1)
    (hc0 : ∀ w ∈ T.S1, LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k w) (σ0.τ0 w) = T.τ0 w) (hC : LocalComponentsDetermined) (hLF : RankinSelbergLocalFactorProperties) (hF : UnitaryCuspFamilyBoundExists)
    (hLi : LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) (hUL : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∃ τ, IsLift 𝒲 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ) :
    ∃ ℒ : LT k n, UnitaryLift.Lift m σ0 ℒ ∧ Lift2X m σ0 ℒ ∧ FamilyMembersTempered m σ0 ∧ ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z →
      ∃ τ : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1)),
      AutomorphicTensorProduct.TwZ T l τ z ∧ ∀ w β i δ, IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (ℒ σ w β i δ) := by
  by_cases hT : ∃ σ 𝒲 z, InT m σ0 σ 𝒲 z
  swap
  · refine ⟨fun _ _ _ _ _ => ⟨0, 0, 0, 0⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim,
      fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim, fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim⟩
    iterate 4 exact fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim
    · exact fun σ 𝒲 z _ _ _ h => (hT ⟨σ, 𝒲, z, h⟩).elim
    · exact fun ρ _ => ⟨1, 1, differentiable_const _, differentiable_const _, one_ne_zero, one_ne_zero,
        fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim⟩
  obtain ⟨σd, 𝒲d, zd, hd⟩ := hT
  obtain ⟨τd, -⟩ := hUL σd 𝒲d zd hd
  have key : ∀ σ : Rep k n, ∃ (τ' : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))) (ℓ : ∀ w : Pl k, LTw n w), ∀ 𝒲 z, InT m σ0 σ 𝒲 z →
      IsLift 𝒲 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ' ∧ ∀ w β i δ, IsRankinSelbergLocalFactor (τ'.loc w) (AutomorphicTensorProduct.ψv w) δ (ℓ w β i δ) := fun σ => by
    by_cases h : ∃ 𝒲 z, InT m σ0 σ 𝒲 z
    · obtain ⟨𝒲, z, h⟩ := h
      obtain ⟨τ', hτ⟩ := hUL σ 𝒲 z h
      have ex : ∀ (w : Pl k) (β : Blocks n) (i : Fin β.r) (δ : SqInt w (β.B i)), ∃ l', IsRankinSelbergLocalFactor (τ'.loc w) (AutomorphicTensorProduct.ψv w) δ l' :=
        fun w β i δ => by
          have : Nonempty (β.B i) := let ⟨a, ha⟩ := β.surj i; ⟨⟨a, ha⟩⟩
          obtain ⟨θ, hθ, -, hb⟩ := hF k _ τ' w (by omega) hτ.unit
          obtain ⟨l', h1, -⟩ := hLF (WeilDeligneTheory.ptV k w) _ (τ'.loc w) (AutomorphicTensorProduct.ψv w) (β.B i) δ θ (by omega) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w)
            (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good τ' w) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS τ' w (by omega)) hθ hb
          exact ⟨l', h1⟩
      choose ℓ hℓ using ex
      refine ⟨τ', ℓ, fun 𝒲' z' h' => ⟨?_, hℓ⟩⟩
      have e := hC k n ψ m σ 𝒲 𝒲' hn hu h.1 h.2.1 h.2.2.1 h'.2.2.1
      exact e ▸ hτ
    · exact ⟨τd, fun _ _ _ _ => ⟨0, 0, 0, 0⟩, fun 𝒲 z h' => (h ⟨𝒲, z, h'⟩).elim⟩
  choose τ ℓ hτ using key
  have hO : LOf m σ0 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ ℓ := fun σ 𝒲 z h => ⟨(hτ σ 𝒲 z h).1, fun w β i δ => by
    rw [hψ]; exact (hτ σ 𝒲 z h).2 w β i δ⟩
  refine ⟨ℓ, hLi k n κ ψ m σ0 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ ℓ hn hu hψ hO, hE k n κ ψ m σ0 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ ℓ hn hu hψ hO,
    h3 k n κ ψ m σ0 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ ℓ hn hu hψ hO, fun σ 𝒲 z h => ⟨τ σ, ?_, (hτ σ 𝒲 z h).2⟩⟩
  have L := (hτ σ 𝒲 z h).1
  exact ⟨L.unit, L.conjSelfDual₂, wt_of l hl L.inf, fun w hw => cl_of h (hS1 ▸ hw) L.split (hc0 w hw)⟩

end CyclicBaseChange.ExactUnitaryLift
