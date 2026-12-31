import Mathlib
import AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.Part01
import AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelProjection
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q

theorem span_subset_PK {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {n n₁ : ℕ} (ι : Fin n₁ → Fin n)
    (E : Set (Fin n → Rg)) (S : Set (Fin n₁ → L)) (hS : S ⊆ ProjectedKernel φ ι E) :
    ∀ y ∈ Submodule.span L S, y ∈ ProjectedKernel φ ι E := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨0, by simp, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, fun e he => by simp [mul_add, Finset.sum_add_distrib, ha e he, hb e he], rfl⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨r • a, fun e he => ?_, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i, φ (e i) * (r * a i) = r * ∑ i, φ (e i) * a i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring), ha e he, mul_zero]

theorem linearSystem_first_property_holds : ProjectedKernelSpannedBySubring := by
  intro Ph _ Rg n n₁ ι E
  obtain ⟨D, B, hD, hB, hBk, hev⟩ := kernel_mem_span_of_system Rg E
  let G : Set (Fin n₁ → Ph) := (fun β q => (β (ι q) : Ph)) '' B
  have hGPK : G ⊆ ProjectedKernel Rg.subtype ι E := by
    rintro _ ⟨β, hβ, rfl⟩
    refine ⟨fun i => (β i : Ph), fun e he => ?_, rfl⟩
    have h1 : ((∑ i, e i * β i : Rg) : Ph) = 0 := by rw [hBk β hβ e he]; rfl
    simpa using h1
  have hPKG : ProjectedKernel Rg.subtype ι E ⊆ Submodule.span Ph G := by
    rintro _ ⟨a, ha, rfl⟩
    have hD' : Rg.subtype D ≠ 0 := by simpa using hD
    have hx := hev Ph Rg.subtype hD' a ha
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft Ph Ph ι) hx
    rw [Set.image_image] at this
    exact this
  obtain ⟨b, hbG, hbs, hbli⟩ := exists_linearIndependent Ph G
  have hbf : b.Finite := hbli.setFinite
  have := hbf.fintype
  let eqv := Fintype.equivFin b
  have hpre : ∀ x : b, ∃ β ∈ B, (fun q => (β (ι q) : Ph)) = x := fun x => hbG x.2
  choose β hβB hβ using hpre
  have hfam : (fun i q => ((β (eqv.symm i) (ι q) : Rg) : Ph)) = (Subtype.val : b → _) ∘ eqv.symm := by
    funext i; exact hβ _
  refine ⟨Fintype.card b, fun i q => β (eqv.symm i) (ι q), ?_, ?_⟩
  · rw [hfam]; exact hbli.comp _ eqv.symm.injective
  · rw [hfam, eqv.symm.surjective.range_comp, Subtype.range_coe, hbs]
    exact Set.Subset.antisymm (fun y hy => span_subset_PK _ ι E G hGPK y hy) hPKG
