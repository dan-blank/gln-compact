import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmooth
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffMumfordSliceTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfCharZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.JacobianKernelSubgroupScheme
namespace FermatProofs.S_AlgebraicGeometry_isIso_of_smooth_of_subsingleton_of_isAlgClosed


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OnePointIso27

theorem main
    (k : Type) [Field k] [IsAlgClosed k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [Smooth g]
    (s : Spec (CommRingCat.of k) ⟶ G) (hs : s ≫ g = 𝟙 _)
    (huniq : ∀ s' : Spec (CommRingCat.of k) ⟶ G, s' ≫ g = 𝟙 _ → s' = s) :
    IsIso g := by
  have hred : IsReduced G := AlgebraicGeometry.isReduced_of_smooth_of_field g
  have hJ : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace g

  set p : G := s (IsLocalRing.closedPoint k) with hp

  have hclosed : ∀ x : G, IsClosed ({x} : Set G) → x = p := by
    intro x hx
    have h1 := huniq (pointOfClosedPoint g x hx) (pointOfClosedPoint_comp g x hx)
    have h2 := pointOfClosedPoint_apply g x hx (IsLocalRing.closedPoint k)
    rw [h1] at h2
    exact h2.symm

  have hspec : ∀ x : G, x ⤳ p := by
    intro x
    obtain ⟨c, hc, hcc⟩ := nonempty_inter_closedPoints (X := G) (Z := closure ({x} : Set G))
      ⟨x, subset_closure (Set.mem_singleton x)⟩ isClosed_closure.isLocallyClosed
    rw [mem_closedPoints_iff] at hcc
    rw [specializes_iff_mem_closure, ← hclosed c hcc]
    exact hc

  obtain ⟨U, hU, hpU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp G.isBasis_affineOpens)
    (TopologicalSpace.Opens.mem_top p)
  have hUtop : U = ⊤ := eq_top_iff.mpr fun x _ => (hspec x).mem_open U.isOpen hpU
  subst hUtop
  have hAff : IsAffine G := by
    have : IsAffine (⊤ : G.Opens) := hU
    exact IsAffine.of_isIso G.topIso.inv
  have hsep : IsSeparated g := inferInstance

  have hlft : LocallyOfFiniteType ((g ≫ s) ≫ g) := by
    rw [Category.assoc, hs, Category.comp_id]; infer_instance
  have hgs : g ≫ s = 𝟙 G := by
    refine ext_of_apply_eq (f := g ≫ s) (g := 𝟙 G) g Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ ?_
    · intro x _ hx
      rw [Scheme.Hom.comp_apply, hclosed x hx, hp]
      show s (g (s (IsLocalRing.closedPoint k))) = (𝟙 G : G ⟶ G) (s (IsLocalRing.closedPoint k))
      have hgx : g (s (IsLocalRing.closedPoint k)) = IsLocalRing.closedPoint k := Subsingleton.elim _ _
      rw [hgx]
      simp
    · rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  exact ⟨⟨s, hgs, hs⟩⟩

end OnePointIso27

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [Smooth g]
    (s : Spec (CommRingCat.of k) ⟶ G) (hs : s ≫ g = 𝟙 _)
    (huniq : ∀ s' : Spec (CommRingCat.of k) ⟶ G, s' ≫ g = 𝟙 _ → s' = s) :
    IsIso g :=
  OnePointIso27.main k g s hs huniq
end S_AlgebraicGeometry_isIso_of_smooth_of_subsingleton_of_isAlgClosed
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isIso_of_smooth_of_subsingleton_of_isAlgClosed
    (k : Type) [Field k] [IsAlgClosed k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [Smooth g]
    (s : Spec (CommRingCat.of k) ⟶ G) (hs : s ≫ g = 𝟙 _)
    (huniq : ∀ s' : Spec (CommRingCat.of k) ⟶ G, s' ≫ g = 𝟙 _ → s' = s) :
    IsIso g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_of_smooth_of_subsingleton_of_isAlgClosed.solution
end


namespace FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_of_forall_mem_kernelPts_eq_one_of_charZero


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hK : ∀ x ∈ kernelPts f L 𝓛, x = L.one (𝟙 (Spec (CommRingCat.of k)))) :
    KernelTrivial f L 𝓛 := by
  classical
  obtain ⟨K, ι, hι, LK, -, hrep⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isClosedImmersion_relativeGroupLaw_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isAlgClosed
      k f hA L hc 𝓛 h𝓛
  have := hι
  have : IsProper f := hA.proper
  have : LocallyOfFiniteType (ι ≫ f) := inferInstance
  have : Smooth (ι ≫ f) := GoodReductionJacobian.RelativeGroupLaw.smooth_of_charZero k (ι ≫ f) LK

  have hlink : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      (∃ κ : Spec (CommRingCat.of k) ⟶ K, κ ≫ ι = x.1) ↔ x ∈ kernelPts f L 𝓛 := by
    intro x
    rw [hrep k (𝟙 _) x, AlgebraicGeometry.Polarisation.mem_kernelPts_iff_nonempty_pullback_sliceAt_mumfordBundle_iso_unit k f L 𝓛 h𝓛 x,
      AlgebraicGeometry.Polarisation.locIsoOnBase_iff_nonempty_iso_of_field]

  obtain ⟨s₀, hs₀⟩ := (hlink (L.one (𝟙 _))).mpr (L.isInStabilizer_one 𝓛 _)
  have hs₀f : s₀ ≫ (ι ≫ f) = 𝟙 _ := by rw [← Category.assoc, hs₀]; exact (L.one (𝟙 _)).2
  have huniq : ∀ s' : Spec (CommRingCat.of k) ⟶ K, s' ≫ (ι ≫ f) = 𝟙 _ → s' = s₀ := by
    intro s' hs'
    have hmem : (⟨s' ≫ ι, by rw [Category.assoc]; exact hs'⟩ : SchemeHomOver (𝟙 _) f) ∈ kernelPts f L 𝓛 :=
      (hlink _).mp ⟨s', rfl⟩
    have h1 : s' ≫ ι = s₀ ≫ ι := by rw [hs₀]; exact congrArg Subtype.val (hK _ hmem)
    exact (cancel_mono ι).mp h1
  have : IsIso (ι ≫ f) := AlgebraicGeometry.isIso_of_smooth_of_subsingleton_of_isAlgClosed k (ι ≫ f) s₀ hs₀f huniq

  intro R _ t x hx
  obtain ⟨κ, hκ⟩ := (hrep R t x).mpr hx
  have hκt : κ = t ≫ s₀ := by
    apply (cancel_mono (ι ≫ f)).mp
    rw [Category.assoc, hs₀f, Category.comp_id, ← Category.assoc, hκ, x.2]
  apply Subtype.ext
  rw [← hκ, hκt, Category.assoc, hs₀]
  have := L.one_natural (𝟙 (Spec (CommRingCat.of k))) t t (Category.comp_id t)
  rw [← this]; rfl
end S_AlgebraicGeometry_Polarisation_kernelTrivial_of_forall_mem_kernelPts_eq_one_of_charZero
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.kernelTrivial_of_forall_mem_kernelPts_eq_one_of_charZero
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hK : ∀ x ∈ kernelPts f L 𝓛, x = L.one (𝟙 (Spec (CommRingCat.of k)))) :
    KernelTrivial f L 𝓛 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_of_forall_mem_kernelPts_eq_one_of_charZero.solution
end
