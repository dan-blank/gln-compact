import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.ComplexAutomorphism

section

section
open Abc.AbelianVariety
namespace Abc.Galois

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem exists_absGalois_restrict (e : AlgNumbers →+* ℂ) {K : AlgNumberField} {σ : RingAut ℂ}
    (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : AbsGalois K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  let _ : Algebra AlgNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : AlgNumbers →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' AlgNumbers x) := fun x =>
    (ψ.restrictNormal_commutes AlgNumbers x).symm
  exact ⟨⟨(ψ.restrictNormal' AlgNumbers).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem ringAut_comp_embedding_eq (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M AlgNumbers)) = e.comp (algebraMap M AlgNumbers) :=
  RingHom.ext fun z => hσ z z.2

end Abc.Galois

end

namespace Abc.Galois

open NumberField IntermediateField
section
variable (k : Type) [Field k] [NumberField k] [Algebra k AlgNumbers]

instance : SMulCommClass (AlgNumbers ≃ₐ[k] AlgNumbers) (𝓞 k) (𝓞 AlgNumbers) :=
  ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k AlgNumbers a * x) = algebraMap k AlgNumbers a * g x
  rw [map_mul, g.commutes])⟩

end

end Abc.Galois

section
open Abc.AbelianVariety
namespace Abc.Galois

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {σ τ : RingAut ℂ}

theorem exists_ringAut_complex_over (e : AlgNumbers →+* ℂ) (g : RingAut AlgNumbers) :
    ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact exists_ringAut_complex_extend e g

theorem countable_algNumbers : Countable AlgNumbers :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ AlgNumbers).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem exists_open_subset_of_countable_cover {ι : Type} [Countable ι] (S₀ : Finset AlgNumbers)
    (C : ι → Set (AbsGalois M))
    (h₁ : ∀ g : AbsGalois M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : AbsGalois M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset AlgNumbers,
      ∀ g' : AbsGalois M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : AbsGalois M) (S : Finset AlgNumbers), (∀ z ∈ S₀, g₀.1 z = z) ∧
      ∀ g : AbsGalois M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := countable_algNumbers
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × AlgNumbers)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : AbsGalois M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgNumbers),
      ∃ y : {g : AbsGalois M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgNumbers, x.2 ⊆ y.2 ∧
        (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : AbsGalois M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, g3⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 g3
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 f3 f4 using st
  let x : ℕ → {g : AbsGalois M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgNumbers :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (f3 _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : AlgNumbers => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have tri : ∀ a b c, ∃ g : RingAut AlgNumbers, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : AlgNumbers →+* AlgNumbers :=
    ⟨⟨⟨G, (tri 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (tri a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (tri 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (tri a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : AbsGalois M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have g0 : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g g0
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine f4 n (x n) g g0 (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end Abc.Galois

end

end
