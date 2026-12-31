import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField

theorem fg_and_trdeg_eq_one_and_exists_nonsquare_of_genus {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] {n : ℕ} (h : IsFunctionFieldOfGenus k M n) :
    (⊤ : IntermediateField k M).FG ∧ Algebra.trdeg k M = 1 ∧ ∃ u : M, ∀ z, z ^ 2 ≠ u := by
  obtain ⟨i, j, l, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have : Algebra.EssFiniteType (Polynomial k) (RatFunc k) := .of_isLocalization _ (nonZeroDivisors (Polynomial k))
    have : Algebra.EssFiniteType k (RatFunc k) := .comp k (Polynomial k) (RatFunc k)
    have : Algebra.EssFiniteType k M := .comp k (RatFunc k) M
    exact fg_top k M
  · have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) := IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial k))
    rw [← trdeg_add_eq k (RatFunc k) (A := M), ← trdeg_add_eq k (Polynomial k) (A := RatFunc k), Polynomial.trdeg_of_isDomain,
      trdeg_eq_zero, trdeg_eq_zero, add_zero, add_zero]
  · obtain ⟨V⟩ := FunctionFieldAdelesRiemannRoch.exists_place (k := k) (F := M)
    obtain ⟨u, -, hu⟩ := FunctionFieldAdelesRiemannRoch.exists_ord_eq V 1
    refine ⟨u, fun z hz => ?_⟩
    rw [← hz, FunctionFieldAdelesRiemannRoch.ord_pow] at hu
    omega

section
variable {K k M Ω : Type} [Field K] [Field k] [Field M] [Field Ω] [Algebra K Ω] [Algebra k M] [Algebra k Ω] [Algebra M Ω]
  [IsScalarTower k M Ω] (hk : ∀ x : Ω, x ∈ algebraicClosure K Ω ↔ x ∈ Set.range (algebraMap k Ω))
  {s : Set M} (hs : adjoin k s = ⊤)
include hk hs

theorem mem_adjoin_image_iff_mem_range_algebraMap (x : Ω) : x ∈ adjoin (algebraicClosure K Ω) (algebraMap M Ω '' s) ↔ x ∈ Set.range (algebraMap M Ω) := by
  have e : Set.range (algebraMap (algebraicClosure K Ω) Ω) = Set.range (algebraMap k Ω) :=
    Set.ext fun x => (Iff.trans ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩ (hk x))
  have e2 := adjoin_map k s (IsScalarTower.toAlgHom k M Ω)
  rw [hs] at e2
  rw [← mem_toSubfield, adjoin_toSubfield, e, ← adjoin_toSubfield, mem_toSubfield]
  refine Iff.trans (by rw [e2]; rfl) (b := x ∈ (⊤ : IntermediateField k M).map (IsScalarTower.toAlgHom k M Ω)) ?_
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, mem_top, hy⟩⟩

theorem gn_adjoin_algebraicClosure [CharZero k] [IsAlgClosed k] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {n : ℕ}
    (h : IsFunctionFieldOfGenus k M n) : IsFunctionFieldOfGenus (algebraicClosure K Ω) (adjoin (algebraicClosure K Ω) (algebraMap M Ω '' s)) n := by
  let _ : Algebra k (algebraicClosure K Ω) := ((algebraMap k Ω).codRestrict _ fun c => (hk _).2 ⟨c, rfl⟩).toAlgebra
  let f : M →+* adjoin (algebraicClosure K Ω) (algebraMap M Ω '' s) :=
    (algebraMap M Ω).codRestrict _ fun c => (mem_adjoin_image_iff_mem_range_algebraMap hk hs _).2 ⟨c, rfl⟩
  refine genus_transport_of_ringEquiv (k' := algebraicClosure K Ω) (fun x => ((hk x).1 x.2).imp fun c hc => Subtype.ext hc)
    (RingEquiv.ofBijective f ⟨f.injective, fun x => ((mem_adjoin_image_iff_mem_range_algebraMap hk hs x).1 x.2).imp fun c hc => Subtype.ext hc⟩)
    (fun c => Subtype.ext (IsScalarTower.algebraMap_apply k M Ω c).symm) h
end

end ProPGrothendieck
