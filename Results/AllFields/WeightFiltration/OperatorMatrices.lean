import Results.AllFields.WeightFiltration.Defs
import Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.Steps

set_option autoImplicit false

noncomputable section

open Function Module

namespace MainClauses.ArithmeticGeometry.Mixed.Gr

section

variable {K A B C : Type} [Field K] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module K A] [Module K B] [Module K C]
  {a : End K A} {b : End K B} {c : End K C}

theorem exists_section {W : Submodule K A} {p : A →ₗ[K] B} (h : W.map p = ⊤) : ∃ s : B →ₗ[K] A, ∀ t, s t ∈ W ∧ p (s t) = t := by
  obtain ⟨s, hs⟩ := (p.domRestrict W).exists_rightInverse_of_surjective ((LinearMap.range_domRestrict _ _).trans h)
  exact ⟨W.subtype ∘ₗ s, fun t => ⟨(s t).2, LinearMap.congr_fun hs t⟩⟩

variable [Infinite K] [Module.Finite K A] [Module.Finite K B] [Module.Finite K C]

end

section

variable {G K : Type} [Field K] {A T T' : OperatorSpace G K}

theorem exists_factor (h : T.IsSubquotient A) : ∃ (p : A.V →ₗ[K] T.V) (s : T.V →ₗ[K] A.V), (∀ t, p (s t) = t) ∧
    (∀ g, T.act g = p ∘ₗ A.act g ∘ₗ s) ∧ ∀ g g' t, p (A.act g (A.act g' (s t))) = T.act g (T.act g' t) := by
  obtain ⟨W, -, p, top, -, act⟩ := h
  obtain ⟨s, hs⟩ := exists_section top
  have one (g t) : p (A.act g (s t)) = T.act g t := by rw [(act g _ (hs t).1).2, (hs t).2]
  exact ⟨p, s, fun t => (hs t).2, fun g => LinearMap.ext fun t => (one g t).symm, fun g g' t => by rw [(act g _ (act g' _ (hs t).1).1).2, one]⟩

theorem exists_map {W W' : Submodule K A.V} (h : A.IsQuotient T W W') (h' : A.IsQuotient T' W W') :
    ∃ φ : T.V →ₗ[K] T'.V, T.IsMap T' φ ∧ Surjective φ := by
  obtain ⟨p, top, ker, act⟩ := h
  obtain ⟨p', top', ker', act'⟩ := h'
  obtain ⟨s, hs⟩ := exists_section top
  have key (x) (hx : x ∈ W) : p' (s (p x)) = p' x := by
    have : s (p x) - x ∈ W ⊓ LinearMap.ker p := ⟨sub_mem (hs _).1 hx, show p _ = 0 by rw [map_sub, (hs _).2, sub_self]⟩
    rw [ker, ← ker'] at this
    exact sub_eq_zero.1 ((map_sub p' _ _).symm.trans this.2)
  refine ⟨p' ∘ₗ s, fun g t => ?_, fun t => ?_⟩
  · change p' (s (T.act g t)) = T'.act g (p' (s t))
    rw [← (act' g _ (hs t).1).2, ← key _ (act g _ (hs t).1).1, (act g _ (hs t).1).2, (hs t).2]
  · obtain ⟨x, hx, rfl⟩ : t ∈ W.map p' := top'.ge trivial
    exact ⟨p x, key x hx⟩

variable [Group G]

def IsRep (A : OperatorSpace G K) : Prop := Module.Finite K A.V ∧ A.act 1 = 1 ∧ ∀ g g', A.act (g * g') = A.act g * A.act g'

theorem IsRep.sq (h : IsRep A) (sq : T.IsSubquotient A) : IsRep T := by
  obtain ⟨p, s, one, act, mul⟩ := exists_factor sq
  have := h.1
  refine ⟨.of_surjective p fun t => ⟨_, one t⟩, LinearMap.ext fun t => ?_, fun g g' => LinearMap.ext fun t => ?_⟩
  · rw [act, h.2.1]
    exact one t
  · rw [act (g * g'), h.2.2]
    exact mul g g' t

theorem IsRep.pi {n : ℕ} {C : Fin n → OperatorSpace G K} (h : ∀ a, IsRep (C a)) : IsRep (.pi C) := by
  have := fun a => (h a).1
  refine ⟨inferInstanceAs (Module.Finite K (∀ a, (C a).V)), LinearMap.ext fun x => funext fun a => ?_, fun g g' => LinearMap.ext fun x => funext fun a => ?_⟩
  · exact LinearMap.congr_fun (h a).2.1 (x a)
  · exact LinearMap.congr_fun ((h a).2.2 g g') (x a)

end

variable {G : Type} [Group G] {ℓ r n : ℕ} [Fact ℓ.Prime] {A T : OperatorSpace G ℚ_[ℓ]} {ρ : G →* GL (Fin r) (PadicAlgCl ℓ)} {τ : G →* GL (Fin n) (PadicAlgCl ℓ)}

section

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module ℚ_[ℓ] U] [Module ℚ_[ℓ] V] [Module ℚ_[ℓ] W] {m : ℕ}
  (a : Basis (Fin m) ℚ_[ℓ] U) (b : Basis (Fin n) ℚ_[ℓ] V) (c : Basis (Fin r) ℚ_[ℓ] W)

def mat : (U →ₗ[ℚ_[ℓ]] V) →+ Matrix (Fin n) (Fin m) (PadicAlgCl ℓ) where
  toFun f := (LinearMap.toMatrix a b f).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

theorem mat_comp (f : V →ₗ[ℚ_[ℓ]] W) (g : U →ₗ[ℚ_[ℓ]] V) : mat b c f * mat a b g = mat a c (f ∘ₗ g) := by
  change Matrix.map _ _ * Matrix.map _ _ = Matrix.map _ _
  rw [LinearMap.toMatrix_comp a b c, Matrix.map_mul]

theorem mat_id : mat a a .id = 1 := by
  change Matrix.map _ _ = _
  rw [LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]

theorem mat_injective : Injective (mat a b) :=
  (Matrix.map_injective (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective).comp (LinearMap.toMatrix a b).injective

end

theorem isRep (h : A.HasMatrix ρ) : IsRep A := by
  obtain ⟨b, hb⟩ := h
  replace hb (g) : (ρ g).val = mat b b (A.act g) := hb g
  refine ⟨.of_basis b, mat_injective b b ?_, fun g g' => mat_injective b b ?_⟩
  · rw [← hb, map_one]
    exact (mat_id b).symm
  · rw [← hb, map_mul, Units.val_mul, hb, hb]
    exact mat_comp b b b _ _

theorem IsRep.matrix (h : IsRep A) : ∃ (r : ℕ) (ρ : G →* GL (Fin r) (PadicAlgCl ℓ)), A.HasMatrix ρ := by
  have := h.1
  let b := Module.finBasis ℚ_[ℓ] A.V
  let M : G →* Matrix _ _ (PadicAlgCl ℓ) :=
    { toFun g := mat b b (A.act g)
      map_one' := by rw [h.2.1]; exact mat_id b
      map_mul' g g' := by rw [h.2.2]; exact (mat_comp b b b _ _).symm }
  exact ⟨_, M.toHomUnits, b, fun _ => rfl⟩

theorem isImage_of {E : Type} [Field E] {ρ : G →* GL (Fin r) E} {τ : G →* GL (Fin n) E} (P : Matrix (Fin n) (Fin r) E) (S : Matrix (Fin r) (Fin n) E)
    (h : ∀ g, (τ g).val = P * ((ρ g).val * S)) : PureGeometricRepresentations.IsImage τ ρ :=
  ⟨⟨⟨fun M => P * (M * S), fun M N => by rw [Matrix.add_mul, Matrix.mul_add]⟩, fun x M => by simp⟩, h⟩

theorem isImage (sq : T.IsSubquotient A) (h : A.HasMatrix ρ) (k : T.HasMatrix τ) : PureGeometricRepresentations.IsImage τ ρ := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := k
  obtain ⟨p, s, -, act, -⟩ := exists_factor sq
  refine isImage_of (mat b c p) (mat c b s) fun g => ?_
  rw [show (ρ g).val = mat b b (A.act g) from hb g, mat_comp, mat_comp, ← act]
  exact hc g

theorem exists_split {k : ℕ} {C : Fin k → OperatorSpace G ℚ_[ℓ]} {n : Fin k → ℕ} {τ : ∀ a, G →* GL (Fin (n a)) (PadicAlgCl ℓ)} (h : (OperatorSpace.pi C).HasMatrix ρ)
    (h' : ∀ a, (C a).HasMatrix (τ a)) : ∃ D : IsobaricReciprocityDirectSums.Split (PadicAlgCl ℓ) r n, D.Rep ρ τ := by
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin r) ℚ_[ℓ] (∀ a, (C a).V), ∀ g, (ρ g).val = mat b b (LinearMap.piMap fun a => (C a).act g) := h
  choose c hc using h'
  replace hc (a g) : (τ a g).val = mat (c a) (c a) ((C a).act g) := hc a g
  refine ⟨⟨fun a => mat b (c a) (.proj a), fun a => mat (c a) b (.single ℚ_[ℓ] (fun a => (C a).V) a), fun a => ?_, fun a a' ne => ?_, ?_⟩, fun g a => ?_⟩
  · rw [mat_comp, LinearMap.proj_comp_single_same, mat_id]
  · rw [mat_comp, LinearMap.proj_comp_single_ne _ _ _ _ ne, map_zero]
  · simp only [mat_comp]
    rw [← map_sum, ← mat_id b]
    exact congrArg _ (LinearMap.ext fun x => by simp [Finset.univ_sum_single])
  · simp only [hb, hc, mat_comp]
    refine ⟨rfl, congrArg _ (LinearMap.ext fun x => funext fun a' => ?_)⟩
    obtain rfl | ne := eq_or_ne a' a
    · simp
    · simp [Pi.single_eq_of_ne ne]

end MainClauses.ArithmeticGeometry.Mixed.Gr
