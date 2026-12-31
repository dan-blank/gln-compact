import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.Valuations.PlacesOfLine.FrobeniusPeriodicSubfield

noncomputable section

namespace PadicSections
namespace G
namespace CcHypTwoB

open HR

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]

theorem kF_eq : kF (K := K) p = FrobeniusPeriodicSubfield.sub (F := HE.Cl K) p :=
  le_antisymm (Subfield.closure_le.2 fun _ hx => hx) fun _ hx => Subfield.subset_closure hx

theorem mem_closureConstants {x : HE.Cl K} : x ∈ kF (K := K) p ↔ ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  rw [kF_eq]; rfl

theorem isAlgClosed_closureConstants : IsAlgClosed (kF (K := K) p) := by
  apply IsAlgClosed.of_exists_root
  intro P hm _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (P.map (kF (K := K) p).subtype) (by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible ‹_›).ne')
  have hP0 : P.map (kF (K := K) p).subtype ≠ 0 := Polynomial.map_ne_zero hm.ne_zero
  have hmem := FrobeniusPeriodicSubfield.mem_of_root (F := HE.Cl K) p hP0 (fun n => by
    rw [Polynomial.coeff_map, ← kF_eq]; exact (P.coeff n).2) hy
  rw [← kF_eq] at hmem
  refine ⟨⟨y, hmem⟩, ?_⟩
  apply (kF (K := K) p).subtype_injective
  rw [map_zero, ← hy, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (p := P) (kF (K := K) p).subtype ⟨y, hmem⟩).symm

theorem map_mem (g : HE.GK K) {x : HE.Cl K} (hx : x ∈ kF (K := K) p) : g x ∈ kF (K := K) p := by
  obtain ⟨n, hn, h⟩ := (mem_closureConstants p).1 hx
  exact (mem_closureConstants p).2 ⟨n, hn, by rw [← map_pow, h]⟩

end CcHypTwoB
end G
end PadicSections
