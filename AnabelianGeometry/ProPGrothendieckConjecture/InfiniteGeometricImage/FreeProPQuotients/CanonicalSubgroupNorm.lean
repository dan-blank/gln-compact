import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.FreeBasis

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Filter PadicInt AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsUniversalNormHom IsFreeProPQuotient)
variable {p : ℕ} {G H A : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {U O : Subgroup G} {s : Finset G}
theorem exists_isCoboundaryOn_of_subtype {M : Type} [AddCommGroup M] {ρ : Representation ℤ G M} {c : G → G → M} {v : U → M} (h : IsCoboundaryOn ⊤ (ρ.comp U.subtype) (fun a b : U => c a b) v) : ∃ u, IsCoboundaryOn U ρ c u :=
  ⟨Function.extend Subtype.val v 0, by simpa only [Subtype.val_injective.extend_apply] using (isCoboundaryOn_top_iff.1 h).1, fun g a k b => by
    have := (isCoboundaryOn_top_iff.1 h).2 ⟨g, a⟩ ⟨k, b⟩
    simp only [← Subtype.val_injective.extend_apply v 0] at this; exact this⟩
theorem Z2.res {M : Type} [AddCommGroup M] {ρ : Representation ℤ G M} {c : G → G → M} (z : Z2 ρ c) (f : H →* G) (k : Continuous f) : Z2 (ρ.comp f) fun a b => c (f a) (f b) :=
  ⟨z.1.comp_continuous (k.prodMap k), fun a b k => by simpa using z.2 _ _ _⟩
theorem DetectsDegreeTwoClasses.trans (h : DetectsDegreeTwoClasses p U) (o : IsOpen (O : Set G)) (k : DetectsDegreeTwoClasses p (O.subgroupOf U)) : DetectsDegreeTwoClasses p O := ⟨o, fun M _ _ ρ c u s t z d =>
  (k.2 M _ _ (u ·) (s.comp U.subtype continuous_subtype_val) t (z.res _ continuous_subtype_val) ⟨d.1.comp_continuous (f := fun a : O.subgroupOf U => (⟨a.1.1, a.2⟩ : O)) ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _),
    fun a m b n => d.2 _ m _ n⟩).elim fun _ q => (exists_isCoboundaryOn_of_subtype q).elim fun v => h.2 M ρ c v s t z⟩
instance normality_property : (DetectingSubgroupsIntersection p G).Normal := ⟨fun _ m g => mem_sInf.2 fun U h => h.1.conj_mem _ (mem_sInf.1 m U h) g⟩
variable [MeasureValuedCocycles.Pf G]
variable [hp : Fact p.Prime] (pr : ProP p G) (de : Dense (Subgroup.closure (s : Set G) : Set G))
include pr de
omit pr de hp
variable [AddCommGroup A] [TopologicalSpace A] [ContinuousAdd A] (o : IsOpen (O : Set G)) {N : Subgroup O} (n : IsOpen (N : Set O)) [O.FiniteIndex]
include o n
end ProPGrothendieck.SO.V
