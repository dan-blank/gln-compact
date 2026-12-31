import ArtinConjecture.SolubleLayers.Lagrangians.Hermitian
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset Module
open scoped Classical
variable {F R W V E Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing R]
  [AddCommGroup W] [Module F W] [Herm F W] [Fintype W] [AddCommGroup V] [Module F V] [Herm F V] [Fintype V]
  [AddCommGroup E] [Module F E] [Herm F E] [Fintype E] [AddCommGroup Ω] [Module R Ω]

variable (F V) in
abbrev MaximalIsotropic := {B : Submodule F V // MaxIso B}
instance : Fintype (MaximalIsotropic F V) := have : Finite (Submodule F V) := .of_injective _ SetLike.coe_injective; .ofFinite _
instance : Nonempty (MaximalIsotropic F V) := let ⟨B, _, h⟩ := exists_maxIso (A := (⊥ : Submodule F V)) bot_le; ⟨B, h⟩
lemma mem_perp_map (g : Uni F V) (B : Submodule F V) (x : V) : g.1 x ∈ perp (B.map g.1.toLinearMap) ↔ x ∈ perp B :=
  ⟨fun h y hy => by simpa using h _ ⟨y, hy, rfl⟩, by rintro h _ ⟨y, hy, rfl⟩; simpa using h y hy⟩
lemma MaxIso.map {B : Submodule F V} (h : MaxIso B) (g : Uni F V) : MaxIso (B.map g.1.toLinearMap) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact (mem_perp_map g B x).2 (h.iso hx), fun x hx h0 => ?_⟩
  obtain ⟨x, rfl⟩ := g.1.surjective x
  exact ⟨x, h.max x ((mem_perp_map g B x).1 hx) (by simpa using h0), rfl⟩
instance : MulAction (Uni F V) (MaximalIsotropic F V) where
  smul g B := ⟨_, B.2.map g⟩
  one_smul B := Subtype.ext B.1.map_id
  mul_smul g h B := Subtype.ext (B.1.map_comp h.1.toLinearMap g.1.toLinearMap)
variable (F W V E) in
structure Tens where
  t : W →ₗ[F] V →ₗ[F] E
  form : ∀ w v w' v', ⟪t w v, t w' v'⟫ = ⟪w, w'⟫ * ⟪v, v'⟫
  spans : ∀ x, (∀ w v, ⟪x, t w v⟫ = 0) → x = 0
attribute [simp] Tens.form

namespace Tens
variable (T : Tens F W V E) {A : Submodule F W} {B : Submodule F V}
def flip : Tens F V W E := ⟨T.t.flip, by simp [mul_comm], fun x h => T.spans x fun w v => h v w⟩
@[simp] lemma flip_t (v : V) (w : W) : T.flip.t v w = T.t w v := rfl
def sub (A : Submodule F W) (B : Submodule F V) : Submodule F E := Submodule.map₂ T.t A B
lemma exists_con (w : W) : ∃ c : E →ₗ[F] V, ∀ x v, ⟪c x, v⟫ = ⟪x, T.t w v⟫ := by
  have h : ∀ x : E, ∃ y : V, ∀ v, ⟪y, v⟫ = ⟪x, T.t w v⟫ := fun x =>
    (riesz (hermitianFormLinearLeft x ∘ₗ T.t w)).imp fun y h v => star_injective (by simpa using h v)
  choose c hc using h
  exact ⟨⟨⟨c, fun _ _ => ext_left F (by simp [hc])⟩, fun _ _ => ext_left F (by simp [hc])⟩, hc⟩
def con (w : W) : E →ₗ[F] V := (T.exists_con w).choose
lemma form_con (w : W) (x : E) (v : V) : ⟪T.con w x, v⟫ = ⟪x, T.t w v⟫ := (T.exists_con w).choose_spec x v
@[simp] lemma con_t (w w' : W) (v : V) : T.con w (T.t w' v) = ⟪w', w⟫ • v := ext_left F (by simp [form_con])
def hat {k : ℕ} (f : Frame A k) (z : Fin k → V) : E := ∑ i, T.t (f.d i) (z i)
lemma form_hat {k : ℕ} (f : Frame A k) (x : E) {w : W} (hw : w ∈ A) (v : V) :
    ⟪x - T.hat f fun i => T.con (f.a i) x, T.t w v⟫ = 0 := by
  rw [sub_left, sub_eq_zero]; conv_lhs => rw [← f.sum w hw]
  simp [hat, form_con]
@[elab_as_elim] lemma induction {p : E → Prop} (x : E) (t : ∀ w v, p (T.t w v)) (add : ∀ x y, p x → p y → p (x + y)) : p x := by
  obtain ⟨f⟩ := exists_frame (S := (⊤ : Submodule F W)) rfl
  rw [sub_eq_zero.1 (T.spans _ fun w v => T.form_hat f x trivial v)]
  exact sum_induction _ p add (by simpa using t 0 0) fun _ _ => t _ _
def lag (A : Submodule F W) (B : Submodule F V) : Submodule F E := T.sub ⊤ B ⊔ T.sub A (perp B)
lemma uni_ext {g g' : Uni F E} (h : ∀ w v, g.1 (T.t w v) = g'.1 (T.t w v)) : g = g' :=
  Uni.ext fun x => T.induction x h fun _ _ a b => by simp [a, b]
lemma exists_map (g : Uni F W × Uni F V) : ∃ u : Uni F E, ∀ w v, u.1 (T.t w v) = T.t (g.1.1 w) (g.2.1 v) := by
  obtain ⟨f⟩ := exists_frame (S := (⊤ : Submodule F W)) rfl
  obtain ⟨u, hu⟩ : ∃ u : E →ₗ[F] E, ∀ w v, u (T.t w v) = T.t (g.1.1 w) (g.2.1 v) :=
    ⟨∑ i, T.t (g.1.1 (f.a i)) ∘ₗ g.2.1.toLinearMap ∘ₗ T.con (f.d i), fun w v => by
      conv_rhs => rw [← f.sum w trivial]
      simp⟩
  exact ⟨Uni.of u fun x y => T.induction x (fun _ _ => T.induction y (by simp [hu]) fun _ _ a b => by simp [a, b])
    fun _ _ a b => by simp [a, b], hu⟩
def map : Uni F W × Uni F V →* Uni F E :=
  .mk' (fun g => (T.exists_map g).choose) fun g h => T.uni_ext fun w v => by
    rw [Subgroup.coe_mul, LinearEquiv.mul_apply, (T.exists_map _).choose_spec, (T.exists_map _).choose_spec, (T.exists_map _).choose_spec]; rfl
@[simp] lemma map_t (g : Uni F W × Uni F V) (w : W) (v : V) : (T.map g).1 (T.t w v) = T.t (g.1.1 w) (g.2.1 v) :=
  (T.exists_map g).choose_spec w v
end Tens

end ArtinSoluble.T.Weil
