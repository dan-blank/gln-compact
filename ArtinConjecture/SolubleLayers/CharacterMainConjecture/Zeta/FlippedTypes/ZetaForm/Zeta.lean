import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Measure
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.DeterminantForms
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Subgroup
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DistinctLeadingPrimes
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.Homomorphisms
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Join
open Z Mix Filter Ultra
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {K : LimitField p} {T : Set (Place p)}
open Iwasawa

theorem completedUnramifiedIntegers_mono {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] F] (le : E ≤ F) : Rec.CompletedUnramifiedIntegers p E ≤ Rec.CompletedUnramifiedIntegers p F :=
  inf_le_inf_right _ (closure_mono (Subring.closure_mono fun _ => Or.imp_left fun ⟨τ, a, e⟩ => by
    obtain ⟨s, rfl⟩ := Rec.emb_surjective E τ
    exact ⟨Rec.emb F s, ⟨a, le a.2⟩, e⟩))

theorem wtUnit_prod {ι : Type} [Fintype ι] {u : (GQ → ℤ) → ℂ_[p]} {v : ι → (GQ → ℤ) → ℂ_[p]} (hu : IsWtUnit u) (hv : ∀ i, IsWtUnit (v i)) :
    IsWtUnit fun k => u k * ∏ i, v i k := ⟨by simp [hu.norm, fun i => (hv i).norm], fun k l => by
  rw [mul_mul_mul_comm, hu.add, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => (hv i).add k l, Finset.prod_mul_distrib, mul_mul_mul_comm]⟩

theorem dvd_den {ι κ A : Type} [Fintype ι] [Fintype κ] [CommRing A] (d : κ → A) (j : ι → κ) (N : ι → ℕ) : ∏ i, d (j i) ^ N i ∣ (∏ j, d j) ^ (∑ i, N i + 1) := by
  rw [pow_succ, ← Finset.prod_pow_eq_pow_sum]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ _)) _).mul_right _

end ArtinSoluble.C.Zeta.Flip.Join
