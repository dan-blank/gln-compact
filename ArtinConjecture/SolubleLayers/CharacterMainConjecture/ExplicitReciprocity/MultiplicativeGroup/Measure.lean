import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Generator
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.MultiplicativeGroup.Data
variable {p : ℕ} [hp : Fact p.Prime] {K ι : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [Fintype ι] [DecidableEq ι] {Ψ g : K → ℂ_[p]} (S : Data p K ι)

theorem exists_rep (N : ℕ) : ∃ r : K → K, ∀ x y, ‖x - r y‖ ≤ ‖S.U.π‖ ^ N ↔ r x = r y := by
  have := LF.ultra p K
  let s : Setoid K := ⟨(‖· - ·‖ ≤ ‖S.U.π‖ ^ N), by simp, by simp [norm_sub_rev], fun a b => (LF.norm_sub_le_max _ _ _).trans (max_le a b)⟩
  exact ⟨fun x => (Quotient.mk s x).out, fun x y => (Quotient.mk_eq_iff_out (s := s)).symm.trans Quotient.out_inj.symm⟩

def rep (N : ℕ) : K → K := (S.exists_rep N).choose
end ArtinSoluble.C.Rec.MultiplicativeGroup.Data
