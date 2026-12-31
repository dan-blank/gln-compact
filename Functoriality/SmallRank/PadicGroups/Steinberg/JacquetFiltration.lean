import Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.PadicGroups.SquareIntegrable.JacquetModules
section
open Polynomial LinearMap
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
section tr
variable {W Z : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] {S : Module.End ℂ W} {A B : Submodule ℂ W}
def IsStableSubmodule₇ (S : Module.End ℂ W) (A : Submodule ℂ W) : Prop := ∀ x ∈ A, S x ∈ A
variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z]
end tr
section fl
variable {V : Type} [AddCommGroup V] [Module ℂ V]
structure Fl (T : Module.End ℂ V) (C : Submodule ℂ V) (N : ℕ) (A : ℕ → Submodule ℂ V) (Φ : Fin N → V →ₗ[ℂ] ℂ)
    (α : Fin N → ℂ) : Prop where
  a0 : A 0 = ⊥
  aN : A N = ⊤
  mo : ∀ i : Fin N, A i ≤ A (i + 1)
  st : ∀ i, IsStableSubmodule₇ T (A i)
  sc : IsStableSubmodule₇ T C
  ker : ∀ i : Fin N, ∀ f ∈ A (i + 1), Φ i f = 0 ↔ f ∈ A i ⊔ C
  eig : ∀ i : Fin N, ∀ f ∈ A (i + 1), Φ i (T f) = α i • Φ i f
  inj : Function.Injective α
variable {T : Module.End ℂ V} {C Y Y' : Submodule ℂ V} {N : ℕ} {A : ℕ → Submodule ℂ V} {Φ : Fin N → V →ₗ[ℂ] ℂ} {α : Fin N → ℂ}
def FlagStepOccurs (A : ℕ → Submodule ℂ V) (Φ : Fin N → V →ₗ[ℂ] ℂ) (Y : Submodule ℂ V) (i : Fin N) : Prop :=
  ∃ f ∈ Y, f ∈ A (i + 1) ∧ Φ i f ≠ 0
theorem IsStableSubmodule₇.aeval (h : IsStableSubmodule₇ T Y) (p : ℂ[X]) : IsStableSubmodule₇ (aeval T p) Y := fun f hf => SymplecticTransfer.G2.aeval_mem h p f hf
namespace Fl
variable (H : Fl T C N A Φ α)
include H
theorem split (c : C ≤ Y) {i : Fin N} {f} (hf : f ∈ Y) (h : f ∈ A (i + 1)) (z : Φ i f = 0) :
    ∃ a ∈ Y, a ∈ A i ∧ f - a ∈ C := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ((H.ker i f h).1 z)
  exact ⟨a, by simpa using sub_mem hf (c hb), ha, by simpa⟩
theorem down (c : C ≤ Y) (le : Y ≤ Y') (h : ∀ i, FlagStepOccurs A Φ Y' i → FlagStepOccurs A Φ Y i) : Y' ≤ Y := by
  have : ∀ i ≤ N, ∀ f ∈ Y', f ∈ A i → f ∈ Y := fun i => by
    induction i with
    | zero => intro _ f _ h; rw [H.a0] at h; simp_all
    | succ i ih =>
      intro hi
      have k : ∀ f ∈ Y', f ∈ A (i + 1) → Φ ⟨i, hi⟩ f = 0 → f ∈ Y := fun f a b z => by
        obtain ⟨x, x1, x2, x3⟩ := H.split (c.trans le) (i := ⟨i, hi⟩) a b z
        simpa using add_mem (c x3) (ih (by omega) x x1 x2)
      intro f a b
      by_cases z : Φ ⟨i, hi⟩ f = 0
      · exact k f a b z
      obtain ⟨g, g1, g2, g3⟩ := h ⟨i, hi⟩ ⟨f, a, b, z⟩
      simpa using add_mem (k (f - (Φ ⟨i, hi⟩ f / Φ ⟨i, hi⟩ g) • g) (sub_mem a (Y'.smul_mem _ (le g1)))
        (sub_mem b (Submodule.smul_mem _ _ g2)) (by simp [div_mul_cancel₀ _ g3])) (Y.smul_mem (Φ ⟨i, hi⟩ f / Φ ⟨i, hi⟩ g) g1)
  exact fun f hf => this N le_rfl f hf (H.aN.ge trivial)
theorem kill (c : C ≤ Y) (s : IsStableSubmodule₇ T Y) (i) (hi : i ≤ N) : ∃ p : ℂ[X],
    (∀ z, (∀ k : Fin N, (k : ℕ) < i → FlagStepOccurs A Φ Y k → α k ≠ z) → p.eval z ≠ 0) ∧ ∀ f ∈ Y, f ∈ A i → aeval T p f ∈ C := by
  induction i with
  | zero => exact ⟨1, by simp, fun f _ h => by rw [H.a0] at h; simp_all⟩
  | succ i ih =>
    obtain ⟨p, p1, p2⟩ := ih (by omega)
    have k : ∀ f ∈ Y, f ∈ A (i + 1) → Φ ⟨i, hi⟩ f = 0 → aeval T p f ∈ C := fun f a b z => by
      obtain ⟨x, x1, x2, x3⟩ := H.split c (i := ⟨i, hi⟩) a b z
      simpa using add_mem (H.sc.aeval p _ x3) (p2 x x1 x2)
    by_cases e : FlagStepOccurs A Φ Y ⟨i, hi⟩
    · refine ⟨p * (X - Polynomial.C (α ⟨i, hi⟩)), fun z h => ?_, fun f a b => ?_⟩
      · simpa [sub_eq_zero] using ⟨p1 z fun k hk => h k (by omega), (h ⟨i, hi⟩ (by simp) e).symm⟩
      · rw [map_mul]
        exact k _ (s.aeval _ _ a) ((H.st _).aeval _ _ b) (by simp [H.eig ⟨i, hi⟩ f b])
    · exact ⟨p, fun z h => p1 z fun k hk => h k (by omega), fun f a b => k f a b (by_contra fun z => e ⟨f, a, b, z⟩)⟩
theorem ev {i : Fin N} {f} (h : f ∈ A (i + 1)) (p : ℂ[X]) : Φ i (aeval T p f) = p.eval (α i) • Φ i f :=
  LocalHarmonicAnalysis.SquareIntegrableExponents.aeval_eig (H.st _) (H.eig i) p f h
theorem inf (c : C ≤ Y) (s : IsStableSubmodule₇ T Y) (c' : C ≤ Y') (s' : IsStableSubmodule₇ T Y') {i} (h : FlagStepOccurs A Φ Y i) (h' : FlagStepOccurs A Φ Y' i) :
    FlagStepOccurs A Φ (Y ⊓ Y') i := by
  obtain ⟨f, a, b, z⟩ := h
  obtain ⟨g, a', b', z'⟩ := h'
  obtain ⟨p, p1, p2⟩ := H.kill (Y := ⊤) le_top (fun _ _ => trivial) i i.2.le
  obtain ⟨x, -, x2, x3⟩ := H.split (Y := ⊤) le_top (f := f - (Φ i f / Φ i g) • g) trivial (sub_mem b (Submodule.smul_mem _ _ b'))
    (by simp [div_mul_cancel₀ _ z'])
  refine ⟨aeval T p f, ⟨s.aeval _ _ a, ?_⟩, (H.st _).aeval _ _ b, ?_⟩
  · simpa using add_mem (c' (add_mem (H.sc.aeval p _ x3) (p2 x trivial x2))) (s'.aeval p _ (Y'.smul_mem (Φ i f / Φ i g) a'))
  · rw [H.ev b]
    simp [z, p1 (α i) fun k hk _ e => by rw [H.inj e] at hk; omega]
end Fl
end fl
end LocalCoefficients.SteinbergJacquetFiltration
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def m0 (n : ℕ) : Fin n → ℤ := fun a => -(a : ℤ)
def mp (n : ℕ) : Fin n → ℤ := fun a => (a : ℤ)
abbrev GG (v : Pl F) (n : ℕ) := GL (Fin n) (Fv F v)
abbrev InducedTrivialRep (v : Pl F) (n : ℕ) := leviInductionSpace ((glD v (Fin n)).L (m0 n)).subtype ((glD v (Fin n)).U (m0 n))
  (1 : Representation ℂ ((glD v (Fin n)).L (m0 n)) ℂ)
abbrev XX (v : Pl F) (n : ℕ) : Representation ℂ (GG v n) (InducedTrivialRep v n) := leviInducedRepresentation _ _ _
abbrev UnipotentCoinvariantKernel₃ (v : Pl F) (n : ℕ) := cv (XX v n) (unipotentRadicalGL (mp n) (Fv F v))
theorem exh (μ : Fin n → ℤ) : IsExhaustedByCompactSubgroups (unipotentRadicalGL μ (Fv F v)) := (glD v (Fin n)).exh (μ := μ) trivial
def al (v : Pl F) (s : Equiv.Perm (Fin n)) (x : Fin n → ℤ) : ℂ :=
  ((qv v ^ ((S (m0 n) (x ∘ s.symm) : ℝ) / 2 - (S (mp n) x : ℝ) / 2) : ℝ) : ℂ)
def x0 (n : ℕ) : Fin n → ℤ := fun a => (n : ℤ) ^ (a : ℕ)
structure Dat (v : Pl F) (n N : ℕ) (A : ℕ → Submodule ℂ (InducedTrivialRep v n)) (s : Fin N → Equiv.Perm (Fin n))
    (Φ : Fin N → InducedTrivialRep v n →ₗ[ℂ] ℂ) : Prop where
  c : WhittakerFunctionals.Cells (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) fun j => permGL _ (s j)
  sup : ∀ i f, f ∈ A i ↔ ∀ g, f.1 g ≠ 0 → g ∈ WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) (fun j => permGL _ (s j)) i
  st : ∀ i, ∀ q ∈ weightParabolicGL v (mp n), ∀ f ∈ A i, XX v n q f ∈ A i
  eig : ∀ x (i : Fin N), ∀ f ∈ A (i + 1), Φ i (XX v n (tG v x) f) = al v (s i) x • Φ i f
  fl : Fl (XX v n (tG v (x0 n))) (UnipotentCoinvariantKernel₃ v n) N A Φ fun i => al v (s i) (x0 n)
theorem FlagStepOccurs.mono {V : Type} [AddCommGroup V] [Module ℂ V] {N} {A : ℕ → Submodule ℂ V} {Φ : Fin N → V →ₗ[ℂ] ℂ} {Y Y' i}
    (h : FlagStepOccurs A Φ Y i) (le : Y ≤ Y') : FlagStepOccurs A Φ Y' i := let ⟨f, a, b⟩ := h; ⟨f, le a, b⟩
end LocalCoefficients.SteinbergJacquetFiltration
end
end
