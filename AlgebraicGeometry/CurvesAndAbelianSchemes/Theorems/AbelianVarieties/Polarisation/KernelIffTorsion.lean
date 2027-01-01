import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.KernelOfSymmetrisedPower
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_mumfordBundle_iso_of_iso


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem MumfordCongr.dualIso {X : Scheme.{0}} {𝓛 𝓛' : X.Modules} (e : 𝓛 ≅ 𝓛') :
    Nonempty (Scheme.Modules.dual 𝓛 ≅ Scheme.Modules.dual 𝓛') :=
  ⟨((MonoidalClosed.internalHom.mapIso e.op).app (𝟙_ X.Modules)).symm⟩

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    {𝓛 𝓛' : A.Modules} (e : 𝓛 ≅ 𝓛') :
    Nonempty (mumfordBundle f L 𝓛 ≅ mumfordBundle f L 𝓛') := by
  obtain ⟨ed⟩ := MumfordCongr.dualIso e
  exact ⟨(Scheme.Modules.pullback (addMor f L)).mapIso e ⊗ᵢ
    ((Scheme.Modules.pullback (pullback.fst f f)).mapIso ed ⊗ᵢ (Scheme.Modules.pullback (pullback.snd f f)).mapIso ed)⟩
end S_AlgebraicGeometry_Polarisation_nonempty_mumfordBundle_iso_of_iso
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_mumfordBundle_iso_of_iso
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    {𝓛 𝓛' : A.Modules} (e : 𝓛 ≅ 𝓛') :
    Nonempty (mumfordBundle f L 𝓛 ≅ mumfordBundle f L 𝓛') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_mumfordBundle_iso_of_iso.solution
end
namespace FermatProofs.PolarisationKernelIffTorsion


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hker : KernelTrivial f L 𝓛₀) (a b : ℕ) (hab : 1 ≤ a + b)
    (𝓛 : A.Modules)
    (e : 𝓛 ≅ Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (negMor f L)).obj 𝓛₀) b)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (y : SchemeHomOver t f) :
    MemKernel f L 𝓛 t y ↔ L.nsmul t (a + b) y = L.one t := by
  have E := LocIsoOnBase.equivalence (pullback.snd f t)

  obtain ⟨e'⟩ := nonempty_mumfordBundle_iso_of_iso f L e
  have hiso : LocIsoOnBase (pullback.snd f t) ((Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L 𝓛))
      ((Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L
        (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (negMor f L)).obj 𝓛₀) b))) :=
    fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso ((Scheme.Modules.pullback (sliceAt f y)).mapIso e')⟩⟩
  have step : MemKernel f L 𝓛 t y ↔
      MemKernel f L (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (negMor f L)).obj 𝓛₀) b) t y := by
    show LocIsoOnBase _ _ _ ↔ LocIsoOnBase _ _ _
    exact ⟨fun h => E.trans (E.symm hiso) h, fun h => E.trans hiso h⟩
  rw [step, memKernel_symmetrisedPower_iff_memKernel_nsmul_add f L hc hA 𝓛₀ h𝓛₀ a b hab R t y]
  constructor
  · intro h
    exact hker R t (L.nsmul t (a + b) y) h
  · intro h
    rw [h]
    exact locIsoOnBase_pullback_sliceAt_mumfordBundle_one_unit_of_commRing f L 𝓛₀ h𝓛₀ R t
end PolarisationKernelIffTorsion
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian open AlgebraicGeometry.Polarisation hiding locIsoOnBase_pullback_sliceAt_mumfordBundle_one_unit_of_commRing nonempty_mumfordBundle_iso_of_iso memKernel_symmetrisedPower_iff_memKernel_nsmul_add

theorem AlgebraicGeometry.Polarisation.memKernel_iff_nsmul_add_eq_one_of_kernelTrivial
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hker : KernelTrivial f L 𝓛₀) (a b : ℕ) (hab : 1 ≤ a + b)
    (𝓛 : A.Modules)
    (e : 𝓛 ≅ Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (negMor f L)).obj 𝓛₀) b)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (y : SchemeHomOver t f) :
    MemKernel f L 𝓛 t y ↔ L.nsmul t (a + b) y = L.one t := by p2m_exact_reverting @_root_.FermatProofs.PolarisationKernelIffTorsion.solution
end
