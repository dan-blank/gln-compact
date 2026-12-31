import ArtinConjecture.AllFields.Assembly.Induction.CoefficientModules
import ArtinConjecture.AllFields.Assembly.StageAnnihilator.PureTensors
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Topology Function
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.StageAnnihilator
open InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {Λ : Type} [CommRing Λ]

section
variable {J : Type} [Fintype J] (w : J ↪ Pl K)
theorem exists_factors : ∃ D : Factors (GLa K N) fun j => GL (Fin N) (Fv K (w j)), (∀ g j, D.cmp g j = localComponentGL (w j) g) ∧
    ∀ y, ∀ v ∉ Set.range w, localComponentGL v (D.loc y) = 1 := by
  have cont (v : Pl K) : Continuous (localToAdelicGL (ι := Fin N) v) := Continuous.units_map _ (continuous_matrix fun i j =>
    (AutomorphicRepresentationsGL.continuous_update_finiteAdele v (a := (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) i j) fun u => by rw [Matrix.one_apply]; split_ifs <;> simp).comp
      (continuous_id.matrix_elem i j))
  have (s : Finset J) : ∃ l : (∀ j, GL (Fin N) (Fv K (w j))) → GLa K N, Continuous l ∧
      (∀ y j, localComponentGL (w j) (l y) = if j ∈ s then y j else 1) ∧ ∀ y, ∀ v ∉ Set.range w, localComponentGL v (l y) = 1 := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => 1, continuous_const, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨l, c, a, b⟩ := ih
      refine ⟨fun y => l y * localToAdelicGL (w i) (y i), c.mul ((cont _).comp (continuous_apply i)), fun y j => ?_, fun y v hv => ?_⟩
      · rcases eq_or_ne j i with rfl | e
        · simp [a, hi, cmp_loc]
        · simp [a, e, cmp_loc_ne (w.injective.ne e)]
      · rw [map_mul, b y v hv, cmp_loc_ne fun e => hv ⟨i, e.symm⟩, one_mul]
  obtain ⟨l, c, a, b⟩ := this .univ
  simp only [Finset.mem_univ, if_true] at a
  have ext {g g' : GLa K N} (p : ∀ j, localComponentGL (w j) g = localComponentGL (w j) g') (q : ∀ v ∉ Set.range w, localComponentGL v g = localComponentGL v g') : g = g' :=
    gl_ext fun v => (em _).elim (by rintro ⟨j, rfl⟩; exact p j) (q v)
  refine ⟨⟨.mk' (fun g j => localComponentGL (w j) g) fun _ _ => funext fun _ => map_mul _ _ _,
    .mk' l fun _ _ => ext (by simp [a]) fun v h => by simp [b _ v h], fun y => funext (a y), fun g y h => ?_,
    continuous_pi fun _ => continuous_cmp _, c⟩, fun _ _ => rfl, b⟩
  have h (j) : localComponentGL (w j) g = 1 := congrFun h j
  exact ext (by simp [h]) fun v h => by simp [b _ v h]

variable (N) in
def fac : Factors (GLa K N) fun j => GL (Fin N) (Fv K (w j)) := (exists_factors w).choose
theorem fac_cmp (g j) : (fac N w).cmp g j = localComponentGL (w j) g := (exists_factors w).choose_spec.1 g j
theorem fac_loc_ne {v} (h : v ∉ Set.range w) (y) : localComponentGL v ((fac N w).loc y) = 1 := (exists_factors w).choose_spec.2 y v h
attribute [irreducible] fac
theorem fac_loc (y j) : localComponentGL (w j) ((fac N w).loc y) = y j := by rw [← fac_cmp, Factors.cmp_loc]
end

variable (K N) in
abbrev Tor : Type := ∀ v : Pl K, Fin N → (Fv K v)ˣ
variable (N S A) in
abbrev TorusQuotient₂ : Type := ∀ a : S × Fin N, (Fv K a.1)ˣ ⧸ A a.1
variable (S A) in
def tq : Tor K N →* TorusQuotient₂ N S A := .mk' (fun t a => QuotientGroup.mk (t a.1 a.2)) fun _ _ => rfl

theorem torusQuotient_apply (t : Tor K N) (a) : tq S A t a = QuotientGroup.mk (t a.1 a.2) := rfl
theorem torusQuotient_surjective : Surjective (tq (N := N) S A) := fun x =>
  ⟨fun v i => if h : v ∈ S then (x (⟨v, h⟩, i)).out else 1, funext fun a => by rw [torusQuotient_apply, dif_pos a.1.2]; exact Quotient.out_eq _⟩
theorem tq_eq_one_iff {t : Tor K N} : tq S A t = 1 ↔ ∀ v ∈ S, ∀ i, t v i ∈ A v := by simp [funext_iff, torusQuotient_apply]
theorem torusQuotient_top (t : Tor K N) : tq S (fun _ => ⊤) t = 1 := tq_eq_one_iff.2 fun _ _ _ => trivial

variable (S) in
def torusDiagonalEmbedding : Tor K N →* GLa K N := (fac N (Embedding.subtype (· ∈ S))).loc.comp
  (.mk' (fun t _ => Loc.diag (t _)) fun _ _ => funext fun _ => map_mul Loc.diag _ _)
theorem cmpGL_dia_of_mem {v} (h : v ∈ S) (t : Tor K N) : localComponentGL v (torusDiagonalEmbedding S t) = Loc.diag (t v) := fac_loc (Embedding.subtype (· ∈ S)) _ ⟨v, h⟩
theorem cmpGL_dia_of_notMem {v} (h : v ∉ S) (t : Tor K N) : localComponentGL v (torusDiagonalEmbedding S t) = 1 := fac_loc_ne (Embedding.subtype (· ∈ S)) (by simpa) _
attribute [irreducible] torusDiagonalEmbedding

variable (S) in
abbrev IsBorelWithTorusPart : GLa K N → Tor K N → Prop := (Chr.mk S (fun _ => ⊤) fun _ _ _ => ()).IsBorelAt

theorem borel_dia (t : Tor K N) : IsBorelWithTorusPart S (torusDiagonalEmbedding S t) t :=
  ⟨fun v h => by rw [cmpGL_dia_of_notMem h]; exact one_mem _, fun v h i j l => by rw [cmpGL_dia_of_mem h]; simp [Loc.IwahoriGroup₂.diag_val, l.ne'],
    fun v h i => by rw [cmpGL_dia_of_mem h]; simp [Loc.IwahoriGroup₂.diag_val]⟩

variable {χ : Chars K N Λ}
theorem mem_ind {M : Type} [AddCommGroup M] [Module Λ M] {f : GLa K N → M} : f ∈ (χ.on S A).ind M ↔ IsLocallyConstant f ∧
    (∀ h t, IsBorelWithTorusPart S h t → tq S A t = 1 → ∀ g, psi S χ t • f (g * h) = f g) ∧
    ∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ h t, IsBorelWithTorusPart S h t ∧ tq S A t = 1 ∧ g * h ∈ C := by
  have this (h t) : (χ.on S A).IsBorelAt h t ↔ IsBorelWithTorusPart S h t ∧ tq S A t = 1 :=
    ⟨fun H => ⟨⟨H.1, H.2, fun v m i => ⟨(H.3 v m i).1, trivial⟩⟩, tq_eq_one_iff.2 fun v m i => (H.3 v m i).2⟩,
      fun ⟨H, e⟩ => ⟨H.1, H.2, fun v m i => ⟨(H.3 v m i).1, tq_eq_one_iff.1 e v m i⟩⟩⟩
  change _ ∧ _ ↔ _
  simp only [this, and_imp, and_assoc]; rfl

structure IsGroupRing {H E B : Type} [CommRing H] [CommGroup E] [CommRing B] (a : H → B) (t : E → B) : Prop where
  ind : ∀ P : B → Prop, (∀ x y, P x → P y → P (x + y)) → (∀ T x, P (a T * t x)) → ∀ b, P b
  lift : ∀ {C : Type} [CommRing C] (f : H →+* C) (g : E →* C), ∃ σ : B →+* C, (∀ T, σ (a T) = f T) ∧ ∀ x, σ (t x) = g x

variable (χ S A) in
structure SchwartzModule₂ (B V : Type) [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] where
  e : V ≃ₗ[Λ] (χ.on S A).ind Λ
  ρ : Representation B (GLq K N) V
  hk : MvPolynomial (Pl K × Fin N) Λ →ₐ[Λ] B
  τ : TorusQuotient₂ N S A →* B
  ring : IsGroupRing hk τ
  e_ρ : ∀ γ v, e (ρ γ v) = (χ.on S A).rho Λ γ (e v)
  map_hecke_smul : ∀ T v, e (hk T • v) = act T (e v)
  e_τ : ∀ t v g, (e (τ (tq S A t)⁻¹ • v)).1 g = psi S χ t * (e v).1 (g * torusDiagonalEmbedding S t)

namespace SchwartzModule₂
variable {B V : Type} [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] (X : SchwartzModule₂ S A χ B V)
def ι : V →ₗ[Λ] GLa K N → Λ := Submodule.subtype _ ∘ₗ X.e.toLinearMap
theorem inj : Injective X.ι := Subtype.val_injective.comp X.e.injective
theorem mem (v) : X.ι v ∈ (χ.on S A).ind Λ := (X.e v).2
theorem range {f} : (∃ v, X.ι v = f) ↔ f ∈ (χ.on S A).ind Λ := ⟨fun ⟨v, e⟩ => e ▸ X.mem v, fun h => ⟨X.e.symm ⟨f, h⟩, by simp [ι]⟩⟩
theorem τ_apply {h t} (H : IsBorelWithTorusPart S h t) (v g) : X.ι (X.τ (tq S A t)⁻¹ • v) g = psi S χ t * X.ι v (g * h) := by
  have := (mem_ind.1 (X.mem v)).2.1 _ _ (isBorelAt_mul (isBorelAt_inv H) (borel_dia t)) (by simp) (g * h)
  rw [inv_mul_cancel, map_one, one_smul, mul_assoc, mul_inv_cancel_left] at this
  rw [← this]; exact X.e_τ t v g
end SchwartzModule₂
end ArtinAllFields.Top.StageAnnihilator
