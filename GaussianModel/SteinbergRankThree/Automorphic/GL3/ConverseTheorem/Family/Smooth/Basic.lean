import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth.Flow

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory ComplexConjugate Topology Filter
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n r d d' : ℕ} {φ φ' : G k n → ℂ} {A A' : ℝ} {ι : Type*}

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.cont (h : IsSmooth φ) : Continuous φ := h.continuous []

namespace Calculus

theorem der_zero (h : IsSmooth φ) (L X g) : HasDerivAt (fun t => derivs L φ (g * flow X t)) (derivs (X :: L) φ g) 0 :=
  (h.differentiable L X g).hasDerivAt

theorem level₂ (h : IsSmooth φ) (h' : IsSmooth φ') (f : ℂ → ℂ → ℂ) : ∃ e, HasLevel e fun g => f (φ g) (φ' g) := by
  obtain ⟨e, he⟩ := h.level
  obtain ⟨e', he'⟩ := h'.level
  refine ⟨e + e', fun a ha g => congrArg₂ f (he a ?_ g) (he' a ?_ g)⟩ <;>
    exact Cong_mono (e := ⇑(e + e')) le_rfl (by simp) ha

theorem isSmooth_of_class (P : (G k n → ℂ) → Prop) (h : ∀ φ, P φ → Continuous φ ∧
    ∀ X, ∃ φ', P φ' ∧ ∀ g, HasDerivAt (fun t => φ (g * flow X t)) (φ' g) 0) (hφ : P φ) (level : ∃ e, HasLevel e φ) :
    IsSmooth φ := by
  have all (L) : P (derivs L φ) := by
    induction L with
    | nil => exact hφ
    | cons X L ih =>
      obtain ⟨φ', p, der⟩ := (h _ ih).2 X
      rwa [show derivs (X :: L) φ = φ' from funext fun g => (der g).deriv]
  exact ⟨level, fun L => (h _ (all L)).1, fun L X g => (((h _ (all L)).2 X).choose_spec.2 g).differentiableAt⟩

end Calculus
open Calculus

theorem isSmooth_of_hasDerivAt (Φ : List (Lie n) → G k n → ℂ) (level : ∃ e, HasLevel e (Φ [])) (cont : ∀ L, Continuous (Φ L))
    (der : ∀ L X g, HasDerivAt (fun t => Φ L (g * flow X t)) (Φ (X :: L) g) 0) :
    IsSmooth (Φ []) ∧ ∀ L, derivs L (Φ []) = Φ L := by
  have e (L) : derivs L (Φ []) = Φ L := by
    induction L with
    | nil => rfl
    | cons X L ih => ext g; rw [derivs, ih]; exact (der L X g).deriv
  exact ⟨⟨level, fun L => e L ▸ cont L, fun L X g => e L ▸ (der L X g).differentiableAt⟩, e⟩

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.derivs (h : IsSmooth φ) (L) : IsSmooth (derivs L φ) :=
  ⟨h.level.imp fun _ e => e.derivs L, fun L' => derivs_append L' L φ ▸ h.continuous _,
    fun L' => derivs_append L' L φ ▸ h.differentiable _⟩

theorem Calculus.add (h : IsSmooth φ) (h' : IsSmooth φ') :
    IsSmooth (φ + φ') ∧ ∀ L, derivs L (φ + φ') = derivs L φ + derivs L φ' :=
  isSmooth_of_hasDerivAt (fun L => derivs L φ + derivs L φ') (level₂ h h' (· + ·))
    (fun L => (h.continuous L).add (h'.continuous L)) fun L X g => (der_zero h L X g).add (der_zero h' L X g)

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.add (h : IsSmooth φ) (h' : IsSmooth φ') : IsSmooth (φ + φ') := (Calculus.add h h').1
theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.mul (h : IsSmooth φ) (h' : IsSmooth φ') : IsSmooth (φ * φ') := by
  let S := AddSubsemigroup.closure (Set.image2 (· * ·) {φ : G k n → ℂ | IsSmooth φ} {φ | IsSmooth φ})
  have mem {φ φ' : G k n → ℂ} (h : IsSmooth φ) (h' : IsSmooth φ') : φ * φ' ∈ S :=
    AddSubsemigroup.subset_closure ⟨φ, h, φ', h', rfl⟩
  refine isSmooth_of_class (· ∈ S) (fun f hf => ?_) (mem h h') (level₂ h h' (· * ·))
  induction hf using AddSubsemigroup.closure_induction with
  | mem f hf =>
    obtain ⟨f, hf : IsSmooth f, f', hf' : IsSmooth f', rfl⟩ := hf
    refine ⟨hf.cont.mul hf'.cont, fun X => ⟨_, add_mem (mem (hf.derivs [X]) hf') (mem hf (hf'.derivs [X])), fun g => ?_⟩⟩
    simpa using (der_zero hf [] X g).fun_mul (der_zero hf' [] X g)
  | add f f' _ _ ih ih' =>
    refine ⟨ih.1.add ih'.1, fun X => ?_⟩
    obtain ⟨a, ha, da⟩ := ih.2 X
    obtain ⟨b, hb, db⟩ := ih'.2 X
    exact ⟨a + b, add_mem ha hb, fun g => (da g).add (db g)⟩

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.comp (hφ : IsSmooth φ) {p : G k r → G k n} {θ : Lie r → Lie n} (hp : Continuous p)
    (h : ∀ g X t, p (g * flow X t) = p g * flow (θ X) t) (level : ∃ e, HasLevel e fun g => φ (p g)) :
    IsSmooth fun g => φ (p g) :=
  (isSmooth_of_hasDerivAt (fun L g => Adelic.derivs (L.map θ) φ (p g)) level (fun _ => (hφ.continuous _).comp hp)
    fun L X g => by simpa only [h, List.map_cons] using der_zero hφ (L.map θ) (θ X) (p g)).1

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.right (h : IsSmooth φ) (a) : IsSmooth (right a φ) := by
  refine h.comp (θ := conjLie a) (continuous_mul_const a) (fun g X t => by rw [mul_assoc, flow_mul, mul_assoc]) ?_
  obtain ⟨q, hq, fix⟩ := exists_hasLevel_iff.1 h.level
  obtain ⟨q', hq', le⟩ := exists_conj_principalCongruenceAdelic a hq
  exact exists_hasLevel_iff.2 ⟨q', hq', fun b hb g => by simpa [mul_assoc] using fix _ (le b hb) (g * a)⟩

end AutomorphicGLn.Family
