import Mathlib

namespace Five.ValuativeLift

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev sp (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem sp_comp (f : R →+* S) (g : S →+* T) : sp (g.comp f) = sp g ≫ sp f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem specMap_inj₄ {f g : R →+* S} (h : sp f = sp g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem exists_eq_specMap₃ (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = sp f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem rep_unique {w w' : R →+* S} (h : sp w ≫ ι = sp w' ≫ ι) : w = w' :=
  specMap_inj₄ ((cancel_mono ι).1 h)

theorem exists_rep (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = sp w ≫ ι := by
  obtain ⟨w, hw⟩ := exists_eq_specMap₃ (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem local_rep [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = sp w ≫ ι := by
  refine exists_rep ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem away (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, sp z ≫ h = sp w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ := exists_rep ι (sp (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [sp_comp, Category.assoc, ← hρ, ← Category.assoc, ← sp_comp, IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem exists_basic {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure Chart {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [chartIsOpenImmersion : IsOpenImmersion ι]
  comp : ι ≫ s = sp (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] Chart.ring Chart.alg Chart.chartIsOpenImmersion

end Five.ValuativeLift
