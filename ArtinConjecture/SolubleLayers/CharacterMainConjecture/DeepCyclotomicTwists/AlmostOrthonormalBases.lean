import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Defs
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {ξ x : Qp p} {M r r' : ℝ} {g k : Γ p}

def FixedSubfield (H : Subgroup (Γ p)) : Subfield (Qp p) :=
  (IntermediateField.fixedField H).toSubfield.copy {x | ∀ g ∈ H, g x = x} (Set.ext fun x => (IntermediateField.mem_fixedField_iff H x).symm)

def stab (ξ : Qp p) : Subgroup (Γ p) := (MulAction.stabilizer (Γ p) ξ).copy {g | g ξ = ξ} rfl

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [CommRing R] {s : Q → Γ p} {e : Q → Qp p}

variable (H ξ s e) in
structure IsBasis : Prop where
  mem : ∀ q, s q ∈ H
  onto : ∀ g ∈ H, ∃ q, s q ξ = g ξ
  fix : ∀ l, e l ∈ FixedSubfield (H ⊓ stab ξ)
  le : ∀ l, ‖e l‖ ≤ 1
  det : (Matrix.of fun q l => s q (e l)).det ≠ 0

open PhiModuleTheory.T.CyclotomicFixedFieldTower PhiModuleTheory.T.AlmostSurjectiveTrace

end ArtinSoluble.C.Deep
