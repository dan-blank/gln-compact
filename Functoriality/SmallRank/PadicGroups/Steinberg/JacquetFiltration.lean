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
theorem sup (c : C ≤ Y) (s : IsStableSubmodule₇ T Y) (c' : C ≤ Y') (s' : IsStableSubmodule₇ T Y') {i} (h : FlagStepOccurs A Φ (Y ⊔ Y') i) : FlagStepOccurs A Φ Y i ∨ FlagStepOccurs A Φ Y' i := by
  by_contra! n
  obtain ⟨p, p1, p2⟩ := H.kill c s N le_rfl
  obtain ⟨q, q1, q2⟩ := H.kill c' s' N le_rfl
  obtain ⟨f, a, b, z⟩ := h
  have : aeval T (p * q) f ∈ C := sup_le (c := C.comap (aeval T (p * q)))
    (fun y h => by rw [Submodule.mem_comap, mul_comm, map_mul]; exact H.sc.aeval _ _ (p2 y h (H.aN.ge trivial)))
    (fun y h => by rw [Submodule.mem_comap, map_mul]; exact H.sc.aeval _ _ (q2 y h (H.aN.ge trivial))) a
  have := (H.ker i _ ((H.st _).aeval _ _ b)).2 (Submodule.mem_sup_right this)
  rw [H.ev b] at this
  simp [z, p1 (α i) fun k _ e e' => n.1 (H.inj e' ▸ e), q1 (α i) fun k _ e e' => n.2 (H.inj e' ▸ e)] at this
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
theorem IsStableSubmodule₇.sup {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {A B} (hA : IsStableSubmodule₇ T A) (hB : IsStableSubmodule₇ T B) : IsStableSubmodule₇ T (A ⊔ B) :=
  fun x => sup_le (c := (A ⊔ B).comap T) (fun y h => Submodule.mem_sup_left (hA y h))
    (fun y h => Submodule.mem_sup_right (hB y h)) (x := x)
def m0 (n : ℕ) : Fin n → ℤ := fun a => -(a : ℤ)
def mp (n : ℕ) : Fin n → ℤ := fun a => (a : ℤ)
abbrev GG (v : Pl F) (n : ℕ) := GL (Fin n) (Fv F v)
abbrev InducedTrivialRep (v : Pl F) (n : ℕ) := leviInductionSpace ((glD v (Fin n)).L (m0 n)).subtype ((glD v (Fin n)).U (m0 n))
  (1 : Representation ℂ ((glD v (Fin n)).L (m0 n)) ℂ)
abbrev XX (v : Pl F) (n : ℕ) : Representation ℂ (GG v n) (InducedTrivialRep v n) := leviInducedRepresentation _ _ _
abbrev UnipotentCoinvariantKernel₃ (v : Pl F) (n : ℕ) := cv (XX v n) (unipotentRadicalGL (mp n) (Fv F v))
theorem lv0 {μ : Fin n → ℤ} (h : Function.Injective μ) : IsLeviIdentification (glD v (Fin n)) ((glD v (Fin n)).levi (m0 n) trivial)
    ((glD v (Fin n)).L (m0 n)).subtype 0 (m0 n) μ :=
  ⟨gt_gl, gt_gl.levi _ (by simp), fun _ => rfl, fun a b => by simp [m0, h.eq_iff, Fin.ext_iff]⟩
theorem m0_inj : Function.Injective (m0 n) := fun a b h => by simpa [m0, Fin.ext_iff] using h
theorem mem_V {f : GG v n → ℂ} : f ∈ InducedTrivialRep v n ↔ FSmooth f ∧ ∀ p ∈ weightParabolicGL v (m0 n), ∀ g, f (p * g) = f g :=
  and_congr_right fun _ => ⟨fun h p hp g => by
    obtain ⟨m, u, hu, rfl⟩ := (lv0 m0_inj).dec hp
    exact h m u hu g, fun h m u hu g => h _ (mul_mem m.2.1 (rad_le_par hu)) g⟩
theorem smX : Smooth (XX v n) := smooth_leviInducedRepresentation _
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
namespace Dat
variable {N : ℕ} {A : ℕ → Submodule ℂ (InducedTrivialRep v n)} {s : Fin N → Equiv.Perm (Fin n)} {Φ : Fin N → InducedTrivialRep v n →ₗ[ℂ] ℂ}
  (H : Dat v n N A s Φ) {P Q R : Submodule ℂ (InducedTrivialRep v n)}
include H
theorem sb (hP : Inv (XX v n) P) : IsStableSubmodule₇ (XX v n (tG v (x0 n))) (P ⊔ UnipotentCoinvariantKernel₃ v n) := IsStableSubmodule₇.sup (hP _) H.fl.sc
end Dat
theorem FlagStepOccurs.mono {V : Type} [AddCommGroup V] [Module ℂ V] {N} {A : ℕ → Submodule ℂ V} {Φ : Fin N → V →ₗ[ℂ] ℂ} {Y Y' i}
    (h : FlagStepOccurs A Φ Y i) (le : Y ≤ Y') : FlagStepOccurs A Φ Y' i := let ⟨f, a, b⟩ := h; ⟨f, le a, b⟩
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
theorem pos {H V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ H V} (hs : Smooth π) {J : Subgroup H} (hJ : IsCompact (J : Set H)) (φ : V →ₗ[ℂ] ℂ) {x a : V}
    (h : x - a ∈ cv π J) (hx : ∀ j ∈ J, φ (π j x) = 0 ∨ φ (π j x) = 1) (h1 : φ x = 1) : ¬ ∀ j ∈ J, φ (π j a) = 0 := fun ha => by
  have := isCompact_iff_compactSpace.1 hJ
  letI : MeasurableSpace J := _root_.borel _
  haveI : BorelSpace J := ⟨rfl⟩
  let μ : Measure J := Measure.haarMeasure ⊤
  have hc : ∀ y, Continuous (fun a : J => φ (π (a⁻¹ : J) y)) := fun y =>
    ((orb_lc hs y).comp φ).continuous.comp (continuous_subtype_val.comp continuous_inv)
  have hi : ∀ y, Integrable (fun a : J => φ (π (a⁻¹ : J) y)) μ := fun y =>
    (hc y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let I : V →ₗ[ℂ] ℂ :=
    { toFun := fun y => ∫ a : J, φ (π (a⁻¹ : J) y) ∂μ
      map_add' := fun y y' => by simp only [map_add]; exact integral_add (hi y) (hi y')
      map_smul' := fun c y => by simp only [map_smul]; exact integral_smul c _ }
  have h0 : I (x - a) = 0 := coinvariantsKer_le₂ (S := LinearMap.ker I) (fun b hb ξ => by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    have := integral_mul_left_eq_self (μ := μ) (fun a : J => φ (π (a⁻¹ : J) ξ)) (⟨b, hb⟩⁻¹ : J)
    simpa [I, pi_mul] using this) h
  have h2 : I a = 0 := by
    show ∫ b : J, φ (π (b⁻¹ : J) a) ∂μ = 0
    simp only [fun b : J => ha _ (b⁻¹).2, integral_zero]
  rw [map_sub, h2, sub_zero] at h0
  have := (Complex.continuous_re.comp (hc x)).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1)
    (HasCompactSupport.of_compactSpace _) (fun b => by rcases hx _ (b⁻¹).2 with e | e <;> simp_all) (by simp [h1])
  exact this.ne' ((integral_re (hi x)).trans (congrArg Complex.re h0))
def kj (n j : ℕ) : Fin n → ℤ := fun a => if (a : ℕ) ≤ j then -(a : ℤ) else -(a : ℤ) + 1
def tv {a b : Fin n} (h : a ≠ b) (c : Fv F v) : GG v n := ⟨transvection a b c, transvection a b (-c),
  by rw [transvection_mul_transvection_same _ _ h]; simp, by rw [transvection_mul_transvection_same _ _ h]; simp⟩
theorem transvection_val_apply₂ {a b : Fin n} (h : a ≠ b) (c : Fv F v) (i k) :
    (tv h c).val i k = (if i = k then 1 else 0) + if a = i ∧ b = k then c else 0 := by
  simp [tv, transvection, single, one_apply]
theorem continuous_transvection {a b : Fin n} (h : a ≠ b) : Continuous (tv (v := v) h) := by
  have : Continuous fun c : Fv F v => transvection a b c := continuous_matrix fun i j => by
    simp only [transvection, Matrix.add_apply, single, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨this, this.comp continuous_neg⟩
theorem perm_mul (s t : Equiv.Perm (Fin n)) : permGL (Fv F v) (s * t) = permGL _ s * permGL _ t :=
  Units.ext (Matrix.ext fun i k => by rw [mul_permGL]; rfl)
theorem perm_one : permGL (Fv F v) (1 : Equiv.Perm (Fin n)) = 1 := Units.ext (by simp [permGL])
theorem diag_ne {b : GG v n} (hb : b ∈ weightParabolicGL v (m0 n)) (i) : b.val i i ≠ 0 := by
  have := b.det_ne_zero
  rw [det_of_upperTriangular (fun i k e => hb i k (by simpa [m0] using e))] at this
  exact Finset.prod_ne_zero_iff.1 this i (by simp)
theorem big {s : Equiv.Perm (Fin n)} (h : (1 : GG v n) ∈ (weightParabolicGL v (m0 n) : Set (GG v n)) * {permGL _ s} * (weightParabolicGL v (mp n) : Set _)) :
    s = 1 := by
  obtain ⟨b, hb, p, hp, e⟩ := GeometricLemmaDoubleCoset.mem_Z.1 h
  have : ∀ k : Fin n, (k : ℕ) ≤ s k := fun k => not_lt.1 fun l => diag_ne hb (s k) (by
    rw [← mul_permGL, eq_inv_of_mul_eq_one_left e.symm]; exact (inv_mem hp : p⁻¹ ∈ _) _ _ (by simpa [mp] using l))
  exact Equiv.ext fun k => Fin.ext ((Finset.sum_eq_sum_iff_of_le fun k _ => this k).1
    (Equiv.sum_comp s fun k => (k : ℕ)).symm k (by simp)).symm
section
variable {a b : Fin n} (ab : (b : ℕ) = a + 1)
include ab
theorem nab : a ≠ b := fun e => by simp [e] at ab
theorem decP {p : GG v n} (hp : p ∈ weightParabolicGL v (kj n a)) : (p ∈ weightParabolicGL v (m0 n) ∧ p.val b a = 0) ∨
    ∃ c, ∃ β ∈ weightParabolicGL v (m0 n), p = β * permGL _ (Equiv.swap a b) * tv (nab ab) c := by
  have z : ∀ i k : Fin n, (k : ℕ) < i → ¬ (i = b ∧ k = a) → p.val i k = 0 := fun i k l h => hp i k (by
    simp only [kj, Fin.ext_iff] at h ⊢; split_ifs <;> omega)
  by_cases h : p.val b a = 0
  · refine .inl ⟨fun i k l => ?_, h⟩
    by_cases e : i = b ∧ k = a
    · rw [e.1, e.2, h]
    · exact z i k (by simpa [m0] using l) e
  refine .inr ⟨p.val b b / p.val b a, p * (tv (nab ab) (p.val b b / p.val b a))⁻¹ * permGL _ (Equiv.swap a b), fun i k l => ?_, by
    rw [mul_assoc (p * _), ← perm_mul, Equiv.swap_mul_self, perm_one]; simp⟩
  have l : (k : ℕ) < i := by simpa [m0] using l
  rw [mul_permGL]
  show (p.val * transvection a b (-(p.val b b / p.val b a)) : Matrix _ _ _) i _ = 0
  by_cases e : k = a
  · subst e
    rw [Equiv.swap_apply_left, mul_transvection_apply_same]
    by_cases e : i = b
    · subst e; field_simp; ring
    · rw [z i k l (by simp [e]), z i b (by simp only [Fin.ext_iff] at e; omega) (by simp [e])]; simp
  by_cases e' : k = b
  · subst e'
    rw [Equiv.swap_apply_right, mul_transvection_apply_of_ne _ _ _ _ (nab ab)]
    exact z _ _ (by omega) (by simp only [Fin.ext_iff]; omega)
  · rw [Equiv.swap_apply_of_ne_of_ne e e', mul_transvection_apply_of_ne _ _ _ _ e']
    exact z _ _ l (by simp [e])
variable {O : Set (GG v n)} (ho : IsOpen O) (hs : ∀ p ∈ weightParabolicGL v (m0 n), ∀ q ∈ weightParabolicGL v (mp n), ∀ g ∈ O, p * g * q ∈ O)
  {s : Equiv.Perm (Fin n)} (hd : s.symm b < s.symm a) (hw : permGL _ s ∈ O)
include hd in
theorem permGL_conj_tv_mem_parGL (c : Fv F v) : (permGL _ s)⁻¹ * tv (nab ab) c * permGL _ s ∈ weightParabolicGL v (mp n) := fun i k l => by
  have l : i < k := by simpa [mp] using l
  rw [perm_conj, transvection_val_apply₂, if_neg (s.injective.ne l.ne), if_neg, add_zero]
  rintro ⟨rfl, rfl⟩
  simp [l.not_gt] at hd
include ho hs hd hw
theorem step1 : permGL _ (Equiv.swap a b * s) ∈ O := by
  have : ∀ᶠ y in 𝓝 (0 : Fv F v), tv (nab ab).symm y * permGL _ s ∈ O :=
    ((continuous_transvection _).mul_const _).continuousAt.eventually_mem (ho.mem_nhds (by
      rwa [show tv (nab ab).symm (0 : Fv F v) = 1 from Units.ext (by simp [tv]), one_mul]))
  obtain ⟨y, y1, y0⟩ := ((this.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  obtain ⟨c, β, hβ, e⟩ := (decP ab (p := tv (nab ab).symm y) fun i k l => by
    rw [transvection_val_apply₂, if_neg (by rintro rfl; simp at l), if_neg, add_zero]
    rintro ⟨rfl, rfl⟩; simp [kj, ab] at l).resolve_left fun h => y0 (by simpa [transvection_val_apply₂, (nab ab).symm] using h.2)
  have := hs _ (inv_mem hβ) _ (inv_mem (permGL_conj_tv_mem_parGL ab hd c)) _ y1
  rw [e] at this; rw [perm_mul]; convert this using 1; group
end
theorem desc {s : Equiv.Perm (Fin n)} (h : s ≠ 1) : ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ s.symm b < s.symm a := by
  by_contra! c
  cases n with
  | zero => exact h (Subsingleton.elim _ _)
  | succ m =>
    have := (Fin.monotone_iff_le_succ.2 fun i => c i.castSucc i.succ (by simp)).strictMono_of_injective s.symm.injective
    have e := (this.range_inj strictMono_id).1 (by simp)
    exact h (inv_eq_one.1 (Equiv.ext (congrFun e)))
theorem one_mem_O {O : Set (GG v n)} (ho : IsOpen O) (hs : ∀ p ∈ weightParabolicGL v (m0 n), ∀ q ∈ weightParabolicGL v (mp n), ∀ g ∈ O, p * g * q ∈ O)
    {s : Equiv.Perm (Fin n)} (hw : permGL _ s ∈ O) : 1 ∈ O := by
  classical
  obtain ⟨t, ht, mx⟩ := Finset.exists_max_image (Finset.univ.filter fun s => permGL (Fv F v) s ∈ O)
    (fun s : Equiv.Perm (Fin n) => ∑ i : Fin n, (i : ℤ) * s.symm i) ⟨s, by simpa⟩
  have ht : permGL _ t ∈ O := by simpa using ht
  by_cases e : t = 1
  · rwa [e, perm_one] at ht
  obtain ⟨a, b, ab, hd⟩ := desc e
  have := mx (Equiv.swap a b * t) (by simpa using step1 ab ho hs hd ht)
  rw [← Equiv.sum_comp (Equiv.swap a b), ← sub_nonpos, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add a b (nab ab) fun x hx => by simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, Equiv.Perm.mul_def]] at this
  simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_self, Equiv.swap_apply_left,
    Equiv.swap_apply_right, ab] at this
  have : (t.symm b : ℕ) < t.symm a := hd
  push_cast at *; nlinarith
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
open Classical
theorem XX_apply_val (g) (f : InducedTrivialRep v n) (x) : (XX v n g f).1 x = f.1 (x * g) := rfl
def FunctionsSupportedIn (O : Set (GG v n)) : Submodule ℂ (InducedTrivialRep v n) where
  carrier := {f | ∀ g ∉ O, f.1 g = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun a b g h => by simp [a g h, b g h]
  smul_mem' := fun c _ a g h => by simp [a g h]
def evalInducedTrivial (g : GG v n) : InducedTrivialRep v n →ₗ[ℂ] ℂ := LinearMap.proj g ∘ₗ Submodule.subtype _
def mulInducedTrivial (φ : InducedTrivialRep v n) : Module.End ℂ (InducedTrivialRep v n) where
  toFun f := ⟨φ.1 * f.1, mem_V.2 ⟨smooth_of_eventually_rightTranslate_eq (by
    filter_upwards [smooth_iff.1 smX φ, smooth_iff.1 smX f] with j a b
    ext g; exact congrArg₂ (· * ·) (congrFun (congrArg Subtype.val a) g) (congrFun (congrArg Subtype.val b) g)),
    fun p hp g => by simp [(mem_V.1 φ.2).2 p hp, (mem_V.1 f.2).2 p hp]⟩⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' c a := Subtype.ext (mul_smul_comm _ _ _)
theorem mulInducedTrivial_apply (φ f : InducedTrivialRep v n) (g) : (mulInducedTrivial φ f).1 g = φ.1 g * f.1 g := rfl
section
variable {P J : Subgroup (GG v n)}
theorem mk_lr {p j} (hp : p ∈ P) (hj : j ∈ J) (g) : DoubleCoset.mk P J (p * g * j) = DoubleCoset.mk P J g :=
  ((CompatibilityTheory.DoubleCoset.eq _ _ _ _).2 ⟨p, hp, j, hj, rfl⟩).symm
theorem mk_l {p} (hp : p ∈ P) (g) : DoubleCoset.mk P J (p * g) = DoubleCoset.mk P J g := by simpa using mk_lr hp J.one_mem g
theorem mk_r {j} (hj : j ∈ J) (g) : DoubleCoset.mk P J (g * j) = DoubleCoset.mk P J g := by simpa using mk_lr P.one_mem hj g
variable (hB : weightParabolicGL v (m0 n) ≤ P) (hJ : IsOpen (J : Set (GG v n)))
def chi (O : DoubleCoset.Quotient (P : Set (GG v n)) J) : InducedTrivialRep v n := ⟨fun g => if DoubleCoset.mk P J g = O then 1 else 0,
  mem_V.2 ⟨smooth_of_eventually_rightTranslate_eq (by
    filter_upwards [hJ.mem_nhds J.one_mem] with j hj
    ext g; simp only [rt, mk_r hj]), fun p hp g => by simp only [mk_l (hB hp)]⟩⟩
theorem chi_val (O g) : (chi hB hJ O).1 g = if DoubleCoset.mk P J g = O then 1 else 0 := rfl
theorem indicator_eq_zero_or_one (O g) : (chi hB hJ O).1 g = 0 ∨ (chi hB hJ O).1 g = 1 := by rw [chi_val]; split_ifs <;> simp
theorem chi_ne {w g} (h : (chi hB hJ (DoubleCoset.mk P J w)).1 g ≠ 0) : ∃ p ∈ P, ∃ j ∈ J, g = p * w * j :=
  (CompatibilityTheory.DoubleCoset.eq _ _ _ _).1 (by_contra fun e => h (if_neg (Ne.symm e)))
theorem chi_sum : ∃ t : Finset (DoubleCoset.Quotient (P : Set (GG v n)) J),
    (∀ O ∈ t, ∃ k ∈ IntegralGLSubgroup v (Fin n), O = DoubleCoset.mk P J k) ∧ ∀ f, ∑ O ∈ t, mulInducedTrivial (chi hB hJ O) f = f := by
  obtain ⟨T, h1, h2⟩ := cover_cosets hJ (integralGLSubgroup_compact (v := v) (ι := Fin n))
  refine ⟨T.image (DoubleCoset.mk P J), fun O hO => ?_, fun f => Subtype.ext (funext fun g => ?_)⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hO; exact ⟨k, h1 k hk, rfl⟩
  obtain ⟨p, k, a, b, rfl⟩ := iwasawa_parabolicGL (m0 n) g
  obtain ⟨t, c, d⟩ := h2 k b
  have : DoubleCoset.mk P J (p * k) ∈ T.image (DoubleCoset.mk P J) :=
    Finset.mem_image.2 ⟨t, c, by rw [← mk_lr (hB a) d]; simp [mul_assoc]⟩
  simp [mulInducedTrivial_apply, chi_val, this]
end
abbrev LevelSubgroupGL (v : Pl F) (n m : ℕ) := (glD v (Fin n)).J m
theorem levelSubgroup_isOpen₂ (m) : IsOpen (LevelSubgroupGL v n m : Set (GG v n)) := (glD v (Fin n)).J_open m
theorem exists_iwahori_factorisation_levelSubgroup {m} (hm : 0 < m) {j} (hj : j ∈ LevelSubgroupGL v n m) : ∃ b ∈ weightParabolicGL v (m0 n), ∃ u ∈ unipotentRadicalGL (mp n) (Fv F v), u ∈ LevelSubgroupGL v n m ∧ j = b * u := by
  obtain ⟨u, hu, p, hp, e⟩ := (glD v (Fin n)).iwahori (μ := mp n) hm trivial (inv_mem hj)
  exact ⟨p⁻¹, inv_mem hp.1, u⁻¹, inv_mem hu.1, inv_mem hu.2, by rw [← _root_.mul_inv_rev, ← e, inv_inv]⟩
theorem casselman_eq_top_of_indicator_mem {M : Submodule ℂ (InducedTrivialRep v n)} (hM : Inv (XX v n) M)
    (h : ∀ m, 0 < m → chi le_rfl (levelSubgroup_isOpen₂ m) (DoubleCoset.mk _ _ 1) ∈ M ⊔ UnipotentCoinvariantKernel₃ v n) : M = ⊤ := by
  have key : ∀ m, 0 < m → chi le_rfl (levelSubgroup_isOpen₂ m) (DoubleCoset.mk _ _ 1) ∈ M := fun m hm => by
    obtain ⟨k, hk, c, hc, e⟩ := Submodule.mem_sup.1 (h m hm)
    set f := chi le_rfl (levelSubgroup_isOpen₂ (v := v) (n := n) m) (DoubleCoset.mk _ _ 1)
    obtain ⟨J0, a, b, hc⟩ := (exh _).cv hc
    set D := glD v (Fin n)
    obtain ⟨r, hr⟩ := D.shrink (μ := mp n) (b.union ((D.J_cpt m).inter_left (D.U_closed (mp n))))
      (Set.union_subset a Set.inter_subset_left) hm
    have hr := hr _ trivial (D.gap_nsmul _ r)
    have tB : D.t (r • mp n) ∈ weightParabolicGL v (m0 n) := (D.t_L trivial _).1
    have tB' : D.t (r • mp n) ∈ weightParabolicGL v (mp n) := (D.t_L trivial _).1
    generalize D.t (r • mp n) = t at hr tB tB'
    let N1 := D.U (mp n) ⊓ (D.J m).comap (MulAut.conj t).toMonoidHom
    have cN : IsCompact (N1 : Set (GG v n)) := (D.isCompact_conj_congruenceSubgroup _ m).inter_left (D.U_closed _)
    have eM : ej smX cN f ∈ M := by
      rw [← e, map_add, ej_eq_zero_of_mem_cv smX cN (cv_mono (B := N1) (fun u hu => ⟨a hu, hr u (.inl hu)⟩) hc), add_zero]
      exact ej_mem_of_invariant smX cN (fun j _ => hM j) hk
    have eS : ej smX cN f ∈ FunctionsSupportedIn {g | ∃ p ∈ weightParabolicGL v (m0 n), ∃ u ∈ N1, g = p * u} := ej_mem_of_invariant smX cN (A := FunctionsSupportedIn {g | ∃ p ∈ weightParabolicGL v (m0 n), ∃ u ∈ N1, g = p * u})
      (fun j hj x hx g hg => hx _ fun ⟨p, hp, u, hu, e⟩ => hg ⟨p, hp, u * j⁻¹, mul_mem hu (inv_mem hj), by
        rw [← mul_assoc, ← e]; simp⟩) fun g hg => by_contra fun z => by
      obtain ⟨p, hp, j, hj, rfl⟩ := chi_ne _ _ z
      obtain ⟨b, hb, u, h1, h2, rfl⟩ := exists_iwahori_factorisation_levelSubgroup hm hj
      exact hg ⟨p * b, mul_mem hp hb, u, ⟨h1, hr u (.inr ⟨h1, h2⟩)⟩, by group⟩
    have eF := ej_mem_fx smX cN f
    have e0 : (ej smX cN f).1 1 ≠ 0 := fun z => pos smX cN (evalInducedTrivial 1) (x := f) (a := ej smX cN f)
      (by rw [← neg_sub]; exact neg_mem (ej_sub_mem_cv smX cN f)) (fun j _ => indicator_eq_zero_or_one le_rfl (levelSubgroup_isOpen₂ m) _ _) (if_pos rfl) fun j hj => by rwa [eF j hj]
    generalize ej smX cN f = e at eM eS eF e0
    have : e = e.1 1 • XX v n t⁻¹ f := Subtype.ext (funext fun g => by
      show _ = e.1 1 * f.1 (g * t⁻¹)
      by_cases z : ∃ p ∈ weightParabolicGL v (m0 n), ∃ u ∈ N1, g = p * u
      · obtain ⟨p, hp, u, hu, rfl⟩ := z
        rw [(mem_V.1 e.2).2 p hp, show f.1 (p * u * t⁻¹) = 1 from if_pos (by
          rw [← mk_lr (mul_mem hp (inv_mem tB)) (show t * u * t⁻¹ ∈ LevelSubgroupGL v n m from hu.2) 1]; simp [mul_assoc]), mul_one]
        simpa [XX_apply_val] using congrArg (fun x : InducedTrivialRep v n => x.1 1) (eF u hu)
      · rw [eS g z, show f.1 (g * t⁻¹) = 0 from by_contra fun y => z ?_, mul_zero]
        obtain ⟨p, hp, j, hj, e⟩ := chi_ne _ _ y
        obtain ⟨b, hb, u, h1, h2, rfl⟩ := exists_iwahori_factorisation_levelSubgroup hm hj
        refine ⟨p * b * t, mul_mem (mul_mem hp hb) tB, t⁻¹ * u * t, ⟨show _ ∈ unipotentRadicalGL _ _ by simpa using par_norm (inv_mem tB') h1, ?_⟩, by
          rw [eq_mul_of_mul_inv_eq e]; group⟩
        simpa [mul_assoc] using h2)
    rw [this] at eM
    simpa [pi_inv'] using hM t _ ((M.smul_mem_iff e0).1 eM)
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨m, hm, hf⟩ := (glD v (Fin n)).exists_mem_fixedVectors_congruence smX f
  obtain ⟨t, h1, h2⟩ := chi_sum le_rfl (levelSubgroup_isOpen₂ (v := v) (n := n) m)
  rw [← h2 f]
  refine sum_mem fun O hO => ?_
  obtain ⟨k, hk, rfl⟩ := h1 O hO
  convert M.smul_mem (f.1 k) (hM k⁻¹ _ (key m hm)) using 1
  refine Subtype.ext (funext fun g => ?_)
  show (if _ then 1 else 0) * f.1 g = f.1 k * if _ then 1 else 0
  by_cases z : DoubleCoset.mk (weightParabolicGL v (m0 n)) (LevelSubgroupGL v n m) g = DoubleCoset.mk _ _ k
  · obtain ⟨p, hp, j, hj, rfl⟩ := (CompatibilityTheory.DoubleCoset.eq _ _ _ _).1 z.symm
    rw [if_pos z, if_pos (by rw [← mk_lr hp ((glD v _).J_conj hk hj) 1]; simp [mul_assoc]), mul_assoc, (mem_V.1 f.2).2 p hp,
      ← XX_apply_val, hf j hj, mul_comm]
  · rw [if_neg z, if_neg, zero_mul, mul_zero]
    intro y
    obtain ⟨p, hp, j, hj, e⟩ := (CompatibilityTheory.DoubleCoset.eq _ _ _ _).1 y.symm
    refine z ?_
    rw [eq_mul_of_mul_inv_eq e, ← mk_lr hp ((glD v _).J_conj (inv_mem hk) hj) k]; simp [mul_assoc]
theorem parabolic_mul_mul_mem_OO {N} {w : Fin N → GG v n} (i) : ∀ p ∈ weightParabolicGL v (m0 n), ∀ q ∈ weightParabolicGL v (mp n),
    ∀ g ∈ WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) w i, p * g * q ∈ WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) w i := fun p hp q hq g hg => by
  simp only [WhittakerFunctionals.OO, Set.mem_iUnion, GeometricLemmaDoubleCoset.mem_Z] at hg ⊢
  obtain ⟨k, hk, a, ha, b, hb, rfl⟩ := hg
  exact ⟨k, hk, p * a, mul_mem hp ha, b * q, mul_mem hb hq, by group⟩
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
open Classical
namespace Dat
variable {N : ℕ} {A : ℕ → Submodule ℂ (InducedTrivialRep v n)} {s : Fin N → Equiv.Perm (Fin n)} {Φ : Fin N → InducedTrivialRep v n →ₗ[ℂ] ℂ}
  (H : Dat v n N A s Φ)
include H
theorem permGL_mem_doubleCosetUnion (i : Fin N) : permGL _ (s i) ∈ WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) (fun j => permGL _ (s j)) (i + 1) :=
  (WhittakerFunctionals.OO_succ_eq_union_doubleCoset i).ge (.inr (WhittakerFunctionals.self_mem_doubleCoset₂ _))
theorem O1 {i : Fin N} (h : (i : ℕ) = 0) : WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) (fun j => permGL _ (s j)) (i + 1) =
    (weightParabolicGL v (m0 n) : Set (GG v n)) * {permGL _ (s i)} * (weightParabolicGL v (mp n) : Set _) := by
  rw [WhittakerFunctionals.OO_succ_eq_union_doubleCoset, h]; simp [WhittakerFunctionals.OO]
theorem s0 {i : Fin N} : s i = 1 ↔ (i : ℕ) = 0 := by
  have k : ∀ i : Fin N, (i : ℕ) = 0 → s i = 1 := fun i h =>
    big ((H.O1 h).le (one_mem_O (H.c.op _) (parabolic_mul_mul_mem_OO _) (H.permGL_mem_doubleCosetUnion i)))
  refine ⟨fun e => ?_, k i⟩
  rw [H.fl.inj (a₁ := i) (a₂ := ⟨0, i.pos⟩) (by simp only [e, k ⟨0, i.pos⟩ rfl])]
theorem g2 {i : Fin N} (h : (i : ℕ) = 0) {M} (hM : Inv (XX v n) M) (e : A (i + 1) ≤ M ⊔ UnipotentCoinvariantKernel₃ v n) : M = ⊤ :=
  casselman_eq_top_of_indicator_mem hM fun m hm => e ((H.sup _ _).2 fun g z => by
    obtain ⟨p, hp, j, hj, rfl⟩ := chi_ne _ _ z
    obtain ⟨b, hb, u, h1, -, rfl⟩ := exists_iwahori_factorisation_levelSubgroup hm hj
    rw [H.O1 h, H.s0.2 h, perm_one]
    exact GeometricLemmaDoubleCoset.mem_Z.2 ⟨p * b, mul_mem hp hb, u, rad_le_par h1, by group⟩)
end Dat
variable {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GG v n) W} {T : InducedTrivialRep v n →ₗ[ℂ] W}
  (hi : Irred σ) (hT : Function.Surjective T) (e : EqOn (XX v n) σ ⊤ T)
include hi hT e
end LocalCoefficients.SteinbergJacquetFiltration
end
end
