import Reciprocity.RegularWeight.RigidGeometry.TateSeries.PolydiscDifferentialForms
import Reciprocity.RegularWeight.RigidGeometry.TateSeries.RestrictedSeries
section

namespace ChangeOfWeight.NullFamilyForms

open Finset ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A}

theorem isNull_sum {α J : Type*} (s : Finset α) {F : α → J → A}
    (h : ∀ a ∈ s, IsNull I (F a)) : IsNull I (fun j => ∑ a ∈ s, F a j) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact IsNull.of_support ∅ (fun j _ => by simp)
  · intro a s ha ih h
    have := (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))
    convert this using 1
    funext j
    simp [Finset.sum_insert ha]

variable {ι : Type*}

theorem isNull_of_shift {c : (ι →₀ ℕ) → A} (hc : IsNull I c) (l : ι) {F : (ι →₀ ℕ) → A}
    (hF : ∀ k j, c (j + Finsupp.single l 1) ∈ I ^ k → F j ∈ I ^ k) : IsNull I F := by
  intro k
  refine ((hc k).preimage (f := fun j => j + Finsupp.single l 1)
    (Set.injOn_of_injective (add_left_injective _))).subset ?_
  intro j hj
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hj ⊢
  exact fun h => hj (hF k j h)

theorem isNull_of_unshift {c : (ι →₀ ℕ) → A} (hc : IsNull I c) (l : ι) {F : (ι →₀ ℕ) → A}
    (hF : ∀ k j, F j ∉ I ^ k → 0 < j l ∧ c (j - Finsupp.single l 1) ∉ I ^ k) : IsNull I F := by
  intro k
  refine ((hc k).image (fun j => j + Finsupp.single l 1)).subset ?_
  intro j hj
  obtain ⟨h1, h2⟩ := hF k j hj
  exact ⟨j - Finsupp.single l 1, h2, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)⟩

variable (I) in
def IsResF (ω : FormCoefficients ι A) : Prop := ∀ K, IsNull I (ω K)

theorem IsResF.scale₃ [Fintype ι] {ω : FormCoefficients ι A} (h : IsResF I ω) (g : ℕ → A) :
    IsResF I (scale₃ g ω) :=
  fun K => (h K).mono fun _ _ hj => Ideal.mul_mem_left _ _ hj

variable [LinearOrder ι]

theorem IsResF.deRhamDifferential_restricted {ω : FormCoefficients ι A} (h : IsResF I ω) : IsResF I (deRhamDifferential₂ ω) := by
  intro K
  unfold ChangeOfWeight.NullFamilyForms.deRhamDifferential₂
  exact isNull_sum K fun i _ => isNull_of_shift (h (K.erase i)) i fun _ _ hj =>
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hj)

end ChangeOfWeight.NullFamilyForms
end
section

namespace ChangeOfWeight.NullFamilyForms

open Finset ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*}

def coeffs (ω : Finset ι → RestrictedSeriesSubalgebra I ι) : FormCoefficients ι A :=
  fun K j => MvPowerSeries.coeff j (ω K : MvPowerSeries ι A)

theorem isResF_coeffs (ω : Finset ι → RestrictedSeriesSubalgebra I ι) : IsResF I (coeffs ω) := fun K => (ω K).2

def ofCoeffs (ω : FormCoefficients ι A) (h : IsResF I ω) : Finset ι → RestrictedSeriesSubalgebra I ι := fun K => ⟨ω K, h K⟩

theorem coeffs_injective : Function.Injective (coeffs (I := I) (ι := ι)) := by
  intro ω ω' h
  funext K
  apply Subtype.ext
  ext j
  exact congrFun (congrFun h K) j

theorem coeffs_zero : coeffs (0 : Finset ι → RestrictedSeriesSubalgebra I ι) = 0 := by
  funext K j
  simp [coeffs]

def IsDegRes (k : ℕ) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) : Prop := ∀ K : Finset ι, K.card ≠ k → ω K = 0

theorem isDeg_coeffs {k : ℕ} {ω : Finset ι → RestrictedSeriesSubalgebra I ι} (h : IsDegRes k ω) :
    IsDeg k (coeffs ω) := by
  intro K hK
  funext j
  simp [coeffs, h K hK]

variable [LinearOrder ι] [Fintype ι]

noncomputable def dRes (ω : Finset ι → RestrictedSeriesSubalgebra I ι) : Finset ι → RestrictedSeriesSubalgebra I ι :=
  ofCoeffs (deRhamDifferential₂ (coeffs ω)) (isResF_coeffs ω).deRhamDifferential_restricted

def rhoRes (ϖ : A) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) : Finset ι → RestrictedSeriesSubalgebra I ι :=
  ofCoeffs (rho ϖ (coeffs ω)) ((isResF_coeffs ω).scale₃ _)

omit [Fintype ι] in
theorem dRes_dRes (ω : Finset ι → RestrictedSeriesSubalgebra I ι) : dRes (dRes ω) = 0 := by
  apply coeffs_injective
  rw [coeffs_zero]
  exact deRhamDifferential_deRhamDifferential (coeffs ω)

end ChangeOfWeight.NullFamilyForms

end
