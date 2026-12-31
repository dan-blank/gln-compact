import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
import Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem exists_real_place_one_le_abs_of_integral {x : F} (hx : x ≠ 0) (h : ∀ v : Pl F, ‖toV v x‖ ≤ 1) : ∃ w, 1 ≤ |re w x| := by
  by_contra! hw
  have h0 := prod_formula (S0 := ∅) hx
  have h1 : ∏ w, |re w x| < ∏ _w : InfinitePlace F, (1 : ℝ) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun w _ => abs_pos.2 ((map_ne_zero _).2 hx)) (fun w _ => hw w)
      Finset.univ_nonempty
  have h2 : finiteAdelicAbs F ∅ (toFiniteAdelesAway F ∅ x) ≤ 1 := (finprod_induction (fun r : ℝ => 0 ≤ r ∧ r ≤ 1) ⟨zero_le_one, le_rfl⟩
    (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩)
    fun v => ⟨norm_nonneg _, h v.1⟩).2
  have h3 : semilocalAbs F ∅ (toSemilocalRing F ∅ x) = ∏ w, |re w x| := by simp [semilocalAbs]; rfl
  have h4 : 0 ≤ ∏ w, |re w x| := by positivity
  rw [h3] at h0; rw [Finset.prod_const_one] at h1; nlinarith
variable {ΦR : C.S} {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
theorem theta_Z (hΦ : IsPureSchwartzTensor Φ) {z : AdelicMetaplecticGroup C M} {e} (h : IsKernelSign C M z e) (x : AdelicMetaplecticGroup C M) :
    theta C M ΦR Φ (z * x) = e * theta C M ΦR Φ x := by
  simp only [theta, ωH_Z hΦ h, tsum_mul_left]
variable {ε : AdelicMetaplecticGroup C M → ℂ}
variable {l : LeviMeasureData F S0 n}
end SymplecticTransfer.AdelicThetaCover
