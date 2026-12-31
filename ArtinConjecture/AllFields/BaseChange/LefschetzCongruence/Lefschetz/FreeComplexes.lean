import ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
import ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFreeComplexes.Basic
import ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFreeComplexes.Cone
import ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFiniteModel.Model
import ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFiniteModel.ResidueFieldReduction
import ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.BaseChange
noncomputable section
namespace ArtinAllFields.Tr
open CategoryTheory Opposite IsLocalRing TensorProduct

variable {W k : Type} [CommRing W] [Field k] {C D P : ChainComplex (ModuleCat.{0} W) ℕ}

def CohIso (u : C ⟶ D) : Prop := ∀ i, IsIso ((coh W i).map u.op)

structure FiniteFree (P : ChainComplex (ModuleCat.{0} W) ℕ) : Prop where
  free : ∀ i, Module.Free W (P.X i)
  finite : ∀ i, Module.Finite W (P.X i)
  bounded : ∃ d, ∀ i, d ≤ i → Subsingleton (P.X i)

abbrev red {R : Type} [CommRing R] (r : W →+* R) : ChainComplex (ModuleCat.{0} W) ℕ ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  (ModuleCat.extendScalars r).mapHomologicalComplex _

theorem CohIso.finiteCoh {u : C ⟶ D} (hu : CohIso u) : FiniteCoh C ↔ FiniteCoh D :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.finiteCoh_iff_of_iso hu

theorem CohIso.lefschetzNumber_eq_of_homotopy {u : C ⟶ D} (hu : CohIso u) {f : C ⟶ C} {g : D ⟶ D} (h : Homotopy (f ≫ u) (u ≫ g)) : lefschetzNumber f = lefschetzNumber g :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.lefschetz_eq_of_isIso_coh hu h

variable [IsDomain W] [IsDiscreteValuationRing W]

theorem FiniteFree.lefschetzNumber_eq_alternating_trace (hP : FiniteFree P) (f : P ⟶ P) : lefschetzNumber f = ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace W _ (f.f i).hom :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.lefschetz_eq_finsum_trace hP.free hP.finite hP.bounded f

theorem FiniteFree.finiteCoh (hP : FiniteFree P) : FiniteCoh P :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.finiteCoh_of_free hP.free hP.finite hP.bounded

variable [IsAdicComplete (maximalIdeal W) W] [∀ i, Module.Free W (C.X i)] [∀ i, Module.Free W (D.X i)] {r : W →+* k}

theorem finiteCoh_iff (hr : Function.Surjective r) : FiniteCoh C ↔
    (∀ i, Module.Finite k (((red r).obj C).homology i)) ∧ ∃ d, ∀ i, d ≤ i → ((red r).obj C).ExactAt i :=
  ArtinAllFieldsProofs.LefschetzFiniteModelHomology.Red.finiteCoh_iff_aux C hr

theorem cohIso_iff (hr : Function.Surjective r) (u : C ⟶ D) : CohIso u ↔ QuasiIso ((red r).map u) :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.coh_iso_iff r hr u

theorem FiniteCoh.exists_model (h : FiniteCoh C) : ∃ (P : _) (u : C ⟶ P), FiniteFree P ∧ CohIso u ∧
    ∀ f : C ⟶ C, ∃ g : P ⟶ P, Nonempty (Homotopy (f ≫ u) (u ≫ g)) := by
  obtain ⟨P, u, hfree, hfin, hbd, hiso, hlift⟩ := ArtinAllFieldsProofs.LefschetzFiniteModelHomology.Model.exists_model h
  exact ⟨P, u, ⟨hfree, hfin, hbd⟩, hiso, hlift⟩

end ArtinAllFields.Tr
