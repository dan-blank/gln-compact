import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCoverCyclotomicAction
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.FiniteConstants
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.RestrictionToConstants
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.ProPSurfaceGroup
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.CurveToSolutionSubfield
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.TowerOfQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Stability

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
theorem exists_finset_lift_actsBy_cyclotomicCharacter {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra ℚ_[p] k]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)} (hS : IsOddProPSurfaceGroup p a b) (ι : k ≃ₐ[ℚ_[p]] Qb p) (T : BranchedGaloisCover k Q) {K1} (h : T.Sol g K1) :
    ∃ B : Finset T.KK, ∀ (σ : k ≃ₐ[ℚ_[p]] k) τ κ, T.LiesOverWithActionFixing σ τ κ B → ActsOnSecondHomologyBy p a b κ (cyclotomicCharacter k p σ.toRingEquiv : ℤ_[p]ˣ) := by
  classical
  obtain ⟨U, J, e⟩ := inF.bcx k (Qb p) Q ι.toRingEquiv.toRingHom T
  obtain ⟨-, B1, H⟩ := sta_holds p Q a b hS U _ (inF.up k (Qb p) Q _ T U J g K1 e h)
  obtain ⟨B, c, hB⟩ := exists_finsets_fixing_finset_constantExtension e B1
  refine ⟨B ∪ c.image fun x => algebraMap k T.KK (ι.symm x), fun σ τ κ o => ?_⟩
  let s : padicAbsGaloisGroup p := (ι.symm.trans σ).trans ι
  have hs : ∀ c, ι.toRingEquiv.toRingHom (σ.toRingEquiv c) = s.toRingEquiv (ι.toRingEquiv.toRingHom c) := fun c => by
    show ι (σ c) = ι (σ (ι.symm (ι c)))
    rw [ι.symm_apply_apply]
  obtain ⟨t, ot, ht⟩ := exists_lift_constantExtension_of_lift (inF.gluing₂ k (Qb p) Q) e σ.toRingEquiv s.toRingEquiv hs o
  rw [← chi_eq p _ σ.toRingEquiv s.toRingEquiv hs]
  refine (H s t κ ⟨ot.1, ot.2.1, hB t (fun z hz => by rw [ht, o.2.2 z (by simp [hz])]) fun x hx => ?_⟩).2
  have h1 := e.cst (ι.symm x)
  have h2 : ι.toRingEquiv.toRingHom (ι.symm x) = x := ι.apply_symm_apply x
  rw [h2] at h1
  rw [← h1, ht, o.2.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))]
theorem exists_quotient_stabilizer_actsBy_cyclotomicCharacter (p : ℕ) [Fact p.Prime] (g : ℕ) (h2 : p ≠ 2) (hg : 2 ≤ g) :
    ∃ (K Ω Q : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra ℚ_[p] K) (_ : FiniteDimensional ℚ_[p] K) (_ : Field Ω) (_ : Algebra K Ω)
      (_ : IsAlgClosed Ω) (L : IntermediateField K Ω) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q)
      (a b : Fin g → Q) (h : Ge L →* Q) (S : Finset Ω), Cv L ∅ ∧ IsProPSurfaceGroup p a b ∧ IsStableUnramifiedProPQuotient L ∅ p h ∧
      ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ S, s x = x) → ActsOnSecondHomologyBy₂ L p a b h s (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) := by
  classical
  obtain ⟨K, Ω, _, _, hK, _, _, _, _, _, M, L, hML, hM, hL, hG, hr⟩ := curveWithDoubleCoverExists_holds ℚ_[p] g
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let _ : Algebra ℚ_[p] (algebraicClosure K Ω) := ((algebraMap K _).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K (algebraicClosure K Ω) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ι⟩ := nonempty_algEquiv_padicAlgClosure p K (algebraicClosure K Ω)
  have hι : Nonempty (algebraicClosure K Ω →+* Qb p) := ⟨ι.toRingEquiv.toRingHom⟩
  obtain ⟨Q, _, _, _, _, a, b, h, hS, hQ, hC, -⟩ := im_core inF pk geometricGroup_comparison prp_holds p h2 hg hι hML hM hL hG hr
  obtain ⟨_, _, hSg⟩ := surfaceQuotientIsProfinite_holds p K Ω Q L ∅ g a b h h2 hL hS hQ
  obtain ⟨⟨T, e, hT⟩, -, h3⟩ := surfaceQuotientTowerComparison_of_galoisActsOnTower (geometricQuotientTower_of geometricGroup_comparison) restrictionToConstantsOpenSurjective_holds galoisActsOnTower_holds p K Ω Q L ∅ g a b h h2 hL hS hQ
  obtain ⟨K1, h1, -⟩ := curve_gives_solutionSubfield_of_genusOverAlgebraicClosure prp_holds (geometricQuotientTower_of geometricGroup_comparison) (genusOverAlgebraicClosure_of_groupComparison geometricGroup_comparison (geometricQuotientTower_of geometricGroup_comparison)) p K Ω Q L ∅ g a b h h2 hL hS hQ hι T e hT M hC
  obtain ⟨B, hB⟩ := exists_finset_lift_actsBy_cyclotomicCharacter hSg ι T h1
  refine ⟨K, Ω, Q, _, ‹_›, _, hK, _, _, ‹_›, L, _, _, ‹_›, ‹_›, a, b, h, B.image e, hL, hS, hQ, fun s hs => ?_⟩
  obtain ⟨σ, τ, κ, o, hτ, hu⟩ := h3 T e hT s
  let σ0 := (algebraicClosure.algEquivOfAlgEquiv (s.restrictScalars K)).restrictScalars ℚ_[p]
  have hσ : ∀ c, algebraMap _ Ω (σ0.toRingEquiv c) = s.toRingEquiv (algebraMap _ Ω c) := fun _ => rfl
  rw [hu, chi_eq p _ _ _ hσ]
  refine hB σ0 τ κ ⟨fun c => e.injective ?_, o.2.1, fun z hz => e.injective ((hτ z).trans (hs _ (Finset.mem_image_of_mem _ hz)))⟩
  exact (hτ _).trans (((congrArg s (e.commutes c)).trans (hσ c).symm).trans (e.commutes _).symm)
theorem sp_of_finite_padic_tower (p : ℕ) [Fact p.Prime] (K K' : Type) [Field K] [Field K'] [Algebra ℚ_[p] K] [Algebra K K'] [FiniteDimensional ℚ_[p] K]
    [FiniteDimensional K K'] : IsSubPadic p K' := by
  let _ : Algebra ℚ_[p] K' := ((algebraMap K K').comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ℚ_[p] K' := Module.Finite.trans K K'
  exact ⟨K', _, ‹_›, intermediateField_fg_of_finiteDimensional ⊤, ⟨RingHom.id K'⟩⟩
end ProPGrothendieck
