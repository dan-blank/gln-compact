import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

instance ac_cptS (h : ℕ) : CompactSpace (padicIntMvPowerSeries p h) :=
  inferInstanceAs (CompactSpace ((Fin h →₀ ℕ) → ℤ_[p]))

instance ac_t2S (h : ℕ) : T2Space (padicIntMvPowerSeries p h) :=
  inferInstanceAs (T2Space ((Fin h →₀ ℕ) → ℤ_[p]))

theorem proP_of_isOpen_subgroup₃ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (hF : ProP p F) {V : Subgroup F} (hV : IsOpen (V : Set F)) : ProP p V := by
  intro N hN _
  have h1 : IsOpen ((N.map V.subtype : Subgroup F) : Set F) := hV.isOpenMap_subtype_val _ hN
  have : (N.map V.subtype).FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen _ h1
    exact Subgroup.finiteIndex_of_finite_quotient
  have h2 : IsOpen (((N.map V.subtype).normalCore : Subgroup F) : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ h1))
  obtain ⟨n, hn⟩ := hF _ h2 inferInstance
  have h3 : N.index ∣ p ^ n := by
    rw [← hn]
    refine Dvd.dvd.trans ?_ (Subgroup.index_dvd_of_le (Subgroup.normalCore_le _))
    rw [Subgroup.index_map_subtype]
    exact Dvd.intro _ rfl
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp h3
  exact ⟨k, hk⟩

theorem ac_cpt {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    {V : Subgroup F} (hV : IsOpen (V : Set F)) : CompactSpace V :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen V hV).isCompact

section Pres
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] {g n : ℕ} {s : ProPSurfaceGroupDuality.Gen g n → V}

theorem ac_top (hP : ProP p V) (hs : ProPSurfaceGroupDuality.Pres p s) (H : Subgroup V) (hH : IsClosed (H : Set V))
    (hsH : ∀ j, s j ∈ H) (v : V) : v ∈ H := by
  have hd := ProPSurfaceGroupDuality.surfaceDuality_generators_dense p V g n s hP hs
  have h1 : Subgroup.closure (Set.range s) ≤ H :=
    (Subgroup.closure_le H).2 (by rintro _ ⟨j, rfl⟩; exact hsH j)
  exact closure_minimal h1 hH (hd v)

end Pres

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
