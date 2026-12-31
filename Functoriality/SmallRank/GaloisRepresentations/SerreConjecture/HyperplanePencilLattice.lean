import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ExtensionClassTransfer
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar)
open EllipticTateModule (ez zO)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleCupProduct
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}

lemma eps_int (g : G) : ∃ n : ℕ, (l : OE E) ∣ integralCyclotomicChar E g - n ∧ ek l g = (n : kl l) := by
  obtain ⟨d, e⟩ : (l : ℤ_[l]) ∣ (ez l g : ℤ_[l]) - ((PadicInt.toZMod (ez l g : ℤ_[l])).val : ℕ) := by
    have := PadicInt.toZMod_spec (ez l g : ℤ_[l])
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ZMod.cast_eq_val] at this
    exact_mod_cast this
  refine ⟨(PadicInt.toZMod (ez l g : ℤ_[l])).val, ⟨OrdinaryLocalFamily.padicIntInclusion₂ E d, ?_⟩, rfl⟩
  have := congrArg (OrdinaryLocalFamily.padicIntInclusion₂ E) e
  simp only [map_sub, map_natCast, map_mul] at this
  exact this

def kE (E : Cf l) : Subfield (kl l) where
  carrier := Set.range (rs E)
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    by_cases h : rs E a = 0
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨u, rfl⟩ := unit_iff.2 fun n => h (residue_eq_zero_iff_norm_lt_one₃.2 n)
      exact ⟨(u⁻¹ : (OE E)ˣ), eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])⟩
def rk (E : Cf l) : OE E →+* kE E := (rs E).codRestrict (kE E) fun o => ⟨o, rfl⟩
@[simp] lemma rk_val (o : OE E) : (rk E o : kl l) = rs E o := rfl
end TotallyRealModularity.H.qc.CocycleCupProduct
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleLattice
open CocycleCupProduct
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}

section red
variable {D : Subgroup G} {ψ : G → (OE E)ˣ} {m : ℕ} {f : Fin m → G → OE E}
lemma residue_cyclotomic_eq_residualCyclotomic (g : G) : rs E (integralCyclotomicChar E g) = ek l g := by
  obtain ⟨n, ⟨y, hy⟩, e⟩ := eps_int (E := E) g
  have := congrArg (rs E) hy
  simp only [map_sub, map_natCast, map_mul, CharP.cast_eq_zero, zero_mul, sub_eq_zero] at this
  rw [this, e]
end red
end TotallyRealModularity.H.qc.CocycleLattice
end
end
