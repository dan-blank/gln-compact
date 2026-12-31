import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneInjectivity.Reduction

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi)
theorem tw_n {M K Ω : Type} [Field M] [Field K] [Field Ω] [Algebra M K] [Normal M K] (S : IntermediateField M K) (g : S →+* Ω) (e : K →+* Ω)
    (h : ∀ c, g (algebraMap M S c) = e (algebraMap M K c)) : ∃ u : K ≃ₐ[M] K, ∀ z : S, e (u z) = g z := by
  let := (e.comp (algebraMap M K)).toAlgebra
  choose r hr using fun z : S => ((Algebra.IsIntegral.isIntegral z).map (⟨g, h⟩ : S →ₐ[M] Ω)).mem_range_algHom_of_minpoly_splits (by
    rw [minpoly.algHom_eq _ g.injective, ← minpoly.algHom_eq S.val Subtype.val_injective]; exact Normal.splits ‹_› _) (⟨e, fun _ => rfl⟩ : K →ₐ[M] Ω)
  replace hr : ∀ z, e (r z) = g z := hr
  let t : S →ₐ[M] K := ⟨⟨⟨⟨r, e.injective (by simp [hr])⟩, fun _ _ => e.injective (by simp only [hr, map_mul])⟩, e.injective (by simp [hr]), fun _ _ => e.injective (by simp only [hr, map_add])⟩,
    fun c => e.injective ((hr _).trans (h c))⟩
  exact ⟨.ofBijective (t.liftNormal K) (Algebra.IsAlgebraic.algHom_bijective _), fun z => (congrArg e (t.liftNormal_commutes K z)).trans (hr z)⟩
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (T : BranchedGaloisCover k G) {V : Subgroup G}
theorem tw_m (c : IsClosed (V : Set G)) {d} (h : ∀ z : fx k T.af V, T.af d z = z) : d ∈ V :=
  let ⟨_, a, b⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 V c _ fun z o => h ⟨z, (tower_mem_fixedField_iff T V z).2 o⟩; T.inj b ▸ a
end
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {T T' : BranchedGaloisCover (Qb p) G} {V V' : Subgroup G}
end ProPGrothendieck.MetabelianQuotients
