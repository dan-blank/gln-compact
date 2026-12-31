import Mathlib
import AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ClassOfProduct
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem map_sum_of_additive_on_addSubgroup {A B ι : Type} [AddCommGroup A] [AddCommGroup B] (H : AddSubgroup A) (γ : A → B)
    (hγ : ∀ g ∈ H, ∀ g' ∈ H, γ (g + g') = γ g + γ g') (s : Finset ι) (g : ι → A) (hg : ∀ i ∈ s, g i ∈ H) :
    γ (∑ i ∈ s, g i) = ∑ i ∈ s, γ (g i) := by
  classical
  have h0 : γ 0 = 0 := by
    have h := hγ 0 H.zero_mem 0 H.zero_mem
    rw [add_zero] at h
    have h2 : γ 0 + 0 = γ 0 + γ 0 := by rw [add_zero]; exact h
    exact (add_left_cancel h2).symm
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, hγ _ (hg b (Finset.mem_insert_self b s)) _
      (AddSubgroup.sum_mem H fun i hi => hg i (Finset.mem_insert_of_mem hi)), ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem map_sum_sub_sum_mem_of_add_sub_mem {A B ι : Type} [AddCommGroup A] [AddCommGroup B] (H : AddSubgroup A) (G : AddSubgroup B) (φ : A → B)
    (hφ : ∀ p ∈ H, ∀ p' ∈ H, φ (p + p') - φ p - φ p' ∈ G) (s : Finset ι) (p : ι → A) (hp : ∀ i ∈ s, p i ∈ H) :
    φ (∑ i ∈ s, p i) - ∑ i ∈ s, φ (p i) ∈ G := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hφ 0 H.zero_mem 0 H.zero_mem
    rw [add_zero, sub_self, zero_sub, neg_mem_iff] at h
    simpa using h
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    have h1 := hφ _ (hp b (Finset.mem_insert_self b s)) _ (AddSubgroup.sum_mem H fun i hi => hp i (Finset.mem_insert_of_mem hi))
    have h2 := ih fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have h3 := add_mem h1 h2
    convert h3 using 1
    abel

end PadicSections.G.LocalCurveModels
