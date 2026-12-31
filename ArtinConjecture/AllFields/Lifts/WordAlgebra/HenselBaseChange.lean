import ArtinConjecture.AllFields.Lifts.WordAlgebra.AlgebraDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts.WordAlgebraLifts
open CategoryTheory IsLocalRing ArtinSoluble ArtinSoluble.CA Polynomial TensorProduct
variable {B R R' V W U 𝔼 : Type} [CommRing B] [CommRing R] [CommRing R'] {g : B →+* R} {g' : R →+* R'} [AddCommGroup V] [Module B V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Ring 𝔼] [Algebra B 𝔼] {I J : Ideal B} {z t : 𝔼}

def IsExt (η : V →ₛₗ[g] W) : Prop := letI := g.toAlgebra; ∃ e : R ⊗[B] V ≃ₗ[R] W, ∀ v, e (1 ⊗ₜ v) = η v

namespace IsExt
variable {η : V →ₛₗ[g] W}

variable (g) in
def of : letI := g.toAlgebra; (R ⊗[B] V ≃ₗ[R] W) → V →ₛₗ[g] W := letI := g.toAlgebra; fun e =>
  ⟨⟨fun v => e (1 ⊗ₜ v), by simp [tmul_add]⟩, fun c v => by dsimp only; rw [tmul_smul, ← algebraMap_smul R c, map_smul]; rfl⟩

theorem mk {e} : IsExt (of g (V := V) (W := W) e) := ⟨e, fun _ => rfl⟩

theorem ind (h : IsExt η) {P : W → Prop} (of : ∀ (r : R) v, P (r • η v)) (add : ∀ a b, P a → P b → P (a + b)) : ∀ w, P w := by
  let _ := g.toAlgebra
  obtain ⟨e, h⟩ := h
  refine e.surjective.forall.2 fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul r v => rw [tmul_eq_smul_one_tmul, map_smul, h]; exact of r v
  | add _ _ a b => rw [map_add]; exact add _ _ a b

theorem lift [Module R U] (h : IsExt η) (f : V →ₛₗ[g] U) : ∃ F : W →ₗ[R] U, ∀ v, F (η v) = f v := by
  let _ := g.toAlgebra
  let _ := Module.compHom U g
  have : IsScalarTower B R U := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨e, h⟩ := h
  exact ⟨LinearMap.liftBaseChange R (⟨f.toAddHom, f.map_smulₛₗ⟩ : V →ₗ[B] U) ∘ₗ e.symm.toLinearMap, fun v => by
    rw [← h, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]; exact one_smul R (f v)⟩

theorem trans [Module R' U] {η' : W →ₛₗ[g'] U} (h : IsExt η) (h' : IsExt η') : ∃ θ : V →ₛₗ[g'.comp g] U, IsExt θ ∧ ∀ v, θ v = η' (η v) := by
  algebraize [g, g', g'.comp g]
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  exact ⟨of _ ((AlgebraTensorModule.cancelBaseChange B R R' R' V).symm ≪≫ₗ e.baseChange R R' _ _ ≪≫ₗ e'), mk, fun v => by rw [← h', ← h]; rfl⟩

theorem ker {P : Type} [AddCommGroup P] [Module B P] [Module R U] (h : IsExt η) (fl : g.Flat) (c : P →ₛₗ[g] U) (φ : P →ₗ[B] V) (φ' : U →ₗ[R] W)
    (co : ∀ f, φ' (c f) = η (φ f)) {K : Submodule B P} {F} (m : F ∈ Submodule.span R (c '' K)) (z : φ' F = 0) :
    F ∈ Submodule.span R (c '' ↑(φ.ker ⊓ K)) := by
  algebraize [g]
  obtain ⟨e, h⟩ := h
  obtain ⟨t, ht : ∀ k : K, t (1 ⊗ₜ k) = c k⟩ := lift (η := of g (.refl R (R ⊗[B] K))) mk (c.comp K.subtype)
  obtain ⟨x, rfl⟩ : F ∈ t.range := Submodule.span_le.2 (by rintro _ ⟨k, m, rfl⟩; exact ⟨_, ht ⟨k, m⟩⟩) m
  have : e.toLinearMap ∘ₗ (φ ∘ₗ K.subtype).baseChange R = φ' ∘ₗ t := LinearMap.ext fun x =>
    x.inductionOn (fun r k => by rw [tmul_eq_smul_one_tmul]; simp [h, ht, co]) fun _ _ a b => by simp only [map_add, a, b]
  obtain ⟨x, rfl⟩ := (Module.Flat.lTensor_exact R (φ ∘ₗ K.subtype).exact_subtype_ker_map x).1 (e.map_eq_zero_iff.1 ((LinearMap.congr_fun this x).trans z))
  clear m z
  induction x using TensorProduct.inductionOn with
  | tmul r v =>
    rw [LinearMap.lTensor_tmul, tmul_eq_smul_one_tmul, map_smul, ht]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨v.2, v.1.2⟩, rfl⟩)
  | add _ _ a b => simpa only [map_add] using add_mem a b

variable [IsLocalRing B] [IsLocalRing R] [IsLocalHom g]

end IsExt

theorem Perf.lift {Y : OperatorCalculus.Cx B} {Y'} (L : OperatorCalculus.Lift g Y Y') (h : Perf (g'.comp g) Y) : Perf g' Y' :=
  fun i => (h i).imp fun _ h => OperatorCalculus.RieszCalculus.of_eq (L.rankAt (z := 1) h) L.map.map_one

theorem Perf.map {Y : OperatorCalculus.Cx B} (h : Perf g Y) (g' : R →+* R') : Perf (g'.comp g) Y :=
  fun i => (h i).imp fun _ h => h.of_ker (by simp +contextual) fun _ u => u.map g'

end ArtinAllFields.GaloisLifts.WordAlgebraLifts
