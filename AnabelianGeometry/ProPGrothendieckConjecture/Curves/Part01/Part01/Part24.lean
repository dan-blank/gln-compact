import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.ValuationRings
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part29

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
section
variable {K E : Type} [Field K] [Field E] {v : AbsoluteValue K ℝ}
theorem valuation_eq_one_iff_mem_inv_mem₃ (W : ValuationSubring K) (u : K) : W.valuation u = 1 ↔ u ≠ 0 ∧ u ∈ W ∧ u⁻¹ ∈ W := by
  rw [le_antisymm_iff, W.valuation_le_one_iff, ← not_lt, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, not_or, not_not]
  tauto
theorem valuation_comap_eq_one_iff₅ (φ : K →+* E) (W : ValuationSubring E) (u : K) : (W.comap φ).valuation u = 1 ↔ W.valuation (φ u) = 1 := by
  rw [valuation_eq_one_iff_mem_inv_mem₃, valuation_eq_one_iff_mem_inv_mem₃, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀, map_ne_zero]
variable (na : IsNonarchimedean v)
include na
end
section
variable {G H : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H] {π : G →* H} (c : Continuous π) (s : Function.Surjective π)
include c s
theorem isOpen_map_of_ker_le (O : OpenSubgroup G) (k : π.ker ≤ O) : IsOpen (O.toSubgroup.map π : Set H) := (c.isClosedMap.isQuotientMap c s).isOpen_preimage.1 (by
  change IsOpen (((O.toSubgroup.map π).comap π : Subgroup G) : Set G)
  rw [Subgroup.comap_map_eq_self k]
  exact O.isOpen)
theorem exists_continuous_hom_descend {M : Type} [Group M] [TopologicalSpace M] {O : Subgroup G} {O' : Subgroup H} (o : IsClosed (O : Set G)) (h : ∀ d, d ∈ O ↔ π d ∈ O') (e : O →* M) (ce : Continuous e)
    (k : ∀ d : O, π d = 1 → e d = 1) : ∃ e' : O' →* M, Continuous e' ∧ ∀ (d : O) (d' : O'), d'.1 = π d → e' d' = e d := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 o.isCompact
  obtain ⟨e', c', he⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift ((π.comp O.subtype).codRestrict O' fun d => (h d).1 d.2) e ((c.comp continuous_subtype_val).subtype_mk _)
    (fun ⟨d, m⟩ => by
      obtain ⟨d, rfl⟩ := s d
      exact ⟨⟨d, (h d).2 m⟩, rfl⟩) ce fun d o => k d (congrArg Subtype.val o)
  exact ⟨e', c', fun d d' o => (congrArg e' (Subtype.ext o)).trans (he d)⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {Y Y' : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {ζ : ℕ → Qb p}
variable {π : Y.Q →* Y'.Q} {T' : BranchedGaloisCover (Qb p) Y'.Q} {ι : T'.KK →ₐ[Qb p] T.KK} {v' : AbsoluteValue T'.KK ℝ} {D' : Derivation (Qb p) T'.KK T'.KK} (sb : IsKernelFixedSubtower T π T' ι)
include sb
variable (hv : ∀ a, v' a = v (ι a) ∧ ι (D' a) = D (ι a))
include hv
end ProPGrothendieck.CurveTowers.A.P
