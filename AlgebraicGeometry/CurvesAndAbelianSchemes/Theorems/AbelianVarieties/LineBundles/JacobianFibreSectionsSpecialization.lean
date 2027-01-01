import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.ResidueUpperSemicontinuity
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.FieldExtension
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geomFibreH0Finrank_pos_of_pos_of_injective_of_isDomain


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    {R : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ι : R →+* Ω) (hinj : Function.Injective ι)
    (hpos : 0 < Scheme.Modules.geomFibreH0Finrank f 𝓜 Ω ι)
    (k : Type) [Field k] [IsAlgClosed k] (s : R →+* k) :
    0 < Scheme.Modules.geomFibreH0Finrank f 𝓜 k s := by
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth

  let Z : Set (PrimeSpectrum R) := {𝔭 : PrimeSpectrum R |
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj 𝓜) ⊤
      1 ≤ Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj 𝓜, ⊤)}
  have hZ : IsClosed Z :=
    Scheme.Modules.isClosed_setOf_le_finrank_sections_pullback_residueField f 𝓜 h𝓜.exists_trivialization 1
  have hZiff : ∀ 𝔭 : PrimeSpectrum R, 𝔭 ∈ Z ↔
      1 ≤ Scheme.Modules.geomFibreH0Finrank f 𝓜 𝔭.asIdeal.ResidueField (algebraMap R 𝔭.asIdeal.ResidueField) :=
    fun 𝔭 => Iff.rfl

  let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ Z := by
    rw [hZiff]
    let κ := η.asIdeal.ResidueField
    have hf₁ : η.asIdeal ≤ RingHom.ker ι := fun x hx => by
      have : x = 0 := hx
      rw [this]; exact Ideal.zero_mem _
    have hf₂ : η.asIdeal.primeCompl ≤ (IsUnit.submonoid Ω).comap ι := fun x hx => by
      show IsUnit (ι x)
      apply IsUnit.mk0 _
      intro h0
      apply hx
      have hx0 : x = 0 := hinj (by rw [h0, map_zero])
      show x ∈ η.asIdeal
      rw [hx0]; exact Ideal.zero_mem _
    let j : κ →+* Ω := Ideal.ResidueField.lift η.asIdeal ι hf₁ hf₂
    have hj : j.comp (algebraMap R κ) = ι := by
      ext r
      exact Ideal.ResidueField.lift_algebraMap η.asIdeal ι hf₁ hf₂ r
    have h1 := hpos
    rw [← hj, Scheme.Modules.geomFibreH0Finrank_comp_eq f 𝓜 h𝓜 κ Ω (algebraMap R κ) j] at h1
    exact h1

  have hmprime : (RingHom.ker s).IsPrime := RingHom.ker_isPrime s
  let m : PrimeSpectrum R := ⟨RingHom.ker s, hmprime⟩
  have hm : m ∈ Z := by
    have hsp : η ⤳ m := (PrimeSpectrum.le_iff_specializes η m).mp (fun x hx => by
      have : x = 0 := hx
      rw [this]; exact Ideal.zero_mem _)
    exact hsp.mem_closed hZ hη
  rw [hZiff] at hm

  let κm := m.asIdeal.ResidueField
  have hg₁ : RingHom.ker s ≤ RingHom.ker s := le_rfl
  have hg₂ : (RingHom.ker s).primeCompl ≤ (IsUnit.submonoid k).comap s := fun x hx => by
    show IsUnit (s x)
    apply IsUnit.mk0 _
    intro h0
    apply hx
    exact h0
  let j : κm →+* k := Ideal.ResidueField.lift (RingHom.ker s) s hg₁ hg₂
  have hj : j.comp (algebraMap R κm) = s := by
    ext r
    exact Ideal.ResidueField.lift_algebraMap (RingHom.ker s) s hg₁ hg₂ r
  rw [← hj, Scheme.Modules.geomFibreH0Finrank_comp_eq f 𝓜 h𝓜 κm k (algebraMap R κm) j]
  exact hm
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_geomFibreH0Finrank_pos_of_pos_of_injective_of_isDomain
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.geomFibreH0Finrank_pos_of_pos_of_injective_of_isDomain
    {R : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ι : R →+* Ω) (hinj : Function.Injective ι)
    (hpos : 0 < Scheme.Modules.geomFibreH0Finrank f 𝓜 Ω ι)
    (k : Type) [Field k] [IsAlgClosed k] (s : R →+* k) :
    0 < Scheme.Modules.geomFibreH0Finrank f 𝓜 k s := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geomFibreH0Finrank_pos_of_pos_of_injective_of_isDomain.solution
end
