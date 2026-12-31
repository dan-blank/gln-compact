import ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Main
import ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.FineGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Zeta ArtinAllFields.Ch ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem pi_triv (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {R : Type} [CommRing R] [Algebra ℤ_[p] R] {S T : Set (Pl K)}
    {w : GA K n → Rˣ} (lS : IsLev p S) (mul : ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, w (a * b) = w a * w b)
    (sm : ∃ U ∈ nhds 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) :
    ∃ m : ℕ, ∀ h : piGrp X 𝔫 lS T, (h : GA K n) ∈ cong m.factorial K n → piChr X 𝔫 lS mul T h = 1 := by
  obtain ⟨U, hU, k⟩ := sm
  obtain ⟨m, hm⟩ := ArtinAllFields.Cx.BorelIwasawa.tower.small U hU
  refine ⟨m, fun h hv => ?_⟩
  have hf : part T (h : GA K n) ∈ 𝔫.fine X S := (Subgroup.mem_inf.1 h.2).1
  change (w (part T (h : GA K n)))⁻¹ = 1
  rw [k _ hf (hm _ (part_mem_cong S (part_mem_cong T hv))), inv_one]

variable (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (R F : Type) [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup F] [Module R F] [Module.Free R F] {S T : Set (Pl K)} {w : GA K n → Rˣ} (lS : IsLev p S) (le : S ⊆ T)
  (mul : ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, w (a * b) = w a * w b)
  (sm : ∃ U ∈ nhds 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) (q : ℕ) [NeZero q]
  (hs : HighSpec X T (piGrp X 𝔫 lS T))
include le mul sm hs

end ArtinAllFieldsProofs.FineGroupModule
