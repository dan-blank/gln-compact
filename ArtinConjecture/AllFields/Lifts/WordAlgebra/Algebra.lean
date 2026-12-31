import ArtinConjecture.AllFields.Lifts.WordAlgebra.HenselBaseChange
noncomputable section
attribute [-simp] smul_eq_zero smul_eq_zero_iff_left smul_eq_zero_iff_right IsRegular.smul_eq_zero_iff_right IsRegular.smul_right_inj
set_option synthInstance.maxHeartbeats 60000
namespace ArtinAllFields.GaloisLifts.WordAlgebraLifts
open CategoryTheory IsLocalRing ArtinSoluble ArtinSoluble.CA Polynomial
variable {B R R' α α' β : Type} [CommRing B] [CommRing R] [CommRing R'] {g : B →+* R} {g' : R →+* R'}

theorem mon_ind {P : FreeAlgebra B α → Prop} (of : ∀ (c : B) w, P (c • mon B w)) (add : ∀ f f', P f → P f' → P (f + f')) (f) : P f := by
  have : f ∈ Submodule.span B (.range (mon B)) := by
    have : f ∈ (Algebra.adjoin B (.range (FreeAlgebra.ι B))).toSubmodule := by simp
    rwa [Algebra.adjoin_eq_span, ← FreeMonoid.mrange_lift] at this
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  exact Finset.sum_induction _ P add (by simpa using of 0 1) fun _ _ => of _ _
@[simp] theorem chg_ι (a : α) : chg g (.ι B a) = .ι R a := let _ := g.toAlgebra; FreeAlgebra.lift_ι_apply ..
@[simp] theorem chg_mon (w : FreeMonoid α) : chg g (mon B w) = mon R w :=
  DFunLike.congr_fun (FreeMonoid.hom_eq (f := (chg g).toMonoidHom.comp (mon B)) (g := mon R) chg_ι) w
@[simp] theorem chg_smul (c : B) (f : FreeAlgebra B α) : chg g (c • f) = g c • chg g f :=
  let _ := g.toAlgebra; (map_smul (FreeAlgebra.lift B (FreeAlgebra.ι R (X := α))) c f).trans (algebraMap_smul R c _).symm
@[simp] theorem chg_chg (f : FreeAlgebra B α) : chg g' (chg g f) = chg (g'.comp g) f := by
  induction f using mon_ind <;> simp [*]
@[simp] theorem form_mon (u : FreeMonoid α → R) (w) : form g u (mon B w) = u w := by
  let _ := g.toAlgebra
  rw [show mon B w = FreeAlgebra.basisFreeMonoid B α w by simp [mon, FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid]]
  exact Module.Basis.constr_basis _ ℕ u w
@[simp] theorem form_chg (u : FreeMonoid α → R') (f) : form g' u (chg g f) = form (g'.comp g) u f := by
  induction f using mon_ind <;> simp [*]

section
variable {𝔼 𝔼' : Type} [Ring 𝔼] [Algebra B 𝔼] [Ring 𝔼'] [Algebra R 𝔼'] {z ε ε' : 𝔼}

theorem IsFit.map [IsLocalRing B] [IsLocalRing R] (h : IsFit B z ε) (g : B →+* R) [IsLocalHom g] (t : 𝔼 →+* 𝔼')
    (ht : ∀ (c : B) a, t (c • a) = g c • t a) : IsFit R (t z) (t ε) := by
  obtain ⟨i, c, ⟨u, a, b⟩, n, s⟩ := h
  refine ⟨by rw [← map_mul, i], c.map t, ⟨t u, by simp only [← map_mul, a, b, and_self]⟩, n, ?_⟩
  rw [← t.map_one, ← map_sub, ← map_mul, ← map_pow]
  exact Submodule.smul_induction_on s (fun r h a _ => ht r a ▸ Submodule.smul_mem_smul (map_nonunit g r h) trivial) fun _ _ a b => by
    rw [map_add]; exact add_mem a b

variable [IsCNL B] [Module.Finite B 𝔼]

end

namespace Mod
variable {M : Mod B α β} {M' : Mod R α β} {M'' : Mod R' α β} {j : ℤ} {ε ε' a b : M.E} {I I' : Ideal B} {r r' : B}

theorem Line.idem (h : M.Line j ε I) : ε * ε = ε := by
  obtain ⟨o, ξ, e, s, -⟩ := h
  ext i v
  rcases eq_or_ne i j with rfl | n
  · obtain ⟨r, h⟩ := s v; simp [h, e]
  · simp [o i n]
theorem Line.conj (h : M.Line j ε I) (v : Val ε (b * a) (1 : B)) : M.Line j (a * ε * b) I := by
  obtain ⟨o, ξ, e, s, an⟩ := h
  have k : ε j (b j (a j ξ)) = ξ := by simpa [e] using LinearMap.congr_fun (congrFun v j) ξ
  exact ⟨fun i n => by simp [o i n], a j ξ, by simp [k], fun v => (s (b j v)).imp fun r e => by simp [e], fun r =>
    .trans ⟨fun h => by simpa [k] using congr(ε j (b j $h)), fun h => by rw [← map_smul, h, map_zero]⟩ (an r)⟩
theorem Line.eq [IsLocalRing B] (h : M.Line j ε I) (h' : M.Line j ε' I') (ne : I ≠ ⊤) (v : Val ε (b * ε' * a) r) (u : IsUnit r) : I = I' := by
  obtain ⟨ξ, e, s, an⟩ := h.top
  obtain ⟨ξ', -, s', an'⟩ := h'.top
  obtain ⟨c, hc⟩ := s' (a j ξ)
  obtain ⟨d, hd⟩ := s (b j ξ')
  have : c * d - r ∈ I := (an _).1 (by simpa [e, hc, hd, sub_smul, sub_eq_zero, mul_smul] using LinearMap.congr_fun (congrFun v j) ξ)
  obtain ⟨uc, ud⟩ := IsUnit.mul_iff.1 <| of_not_not fun n : c * d ∈ maximalIdeal B => (Submodule.sub_mem_iff_right _ n).1 (le_maximalIdeal ne this) u
  ext t
  refine ⟨fun h => (I'.mul_unit_mem_iff_mem uc).1 ((an' _).1 ?_), fun h => (I.mul_unit_mem_iff_mem ud).1 ((an _).1 ?_)⟩
  · simpa [hc, mul_smul] using congr(ε' j (a j $((an t).2 h)))
  · simpa [hd, mul_smul] using congr(ε j (b j $((an' t).2 h)))
@[simp] theorem act_ι (l) : M.act (.ι B l) = M.Z l := FreeAlgebra.lift_ι_apply ..
@[simp] theorem Ext.hom_Z (X : M.Ext M' g) (l) : X.hom (M.Z l) = M'.Z l := funext (X.choose_spec.1 l)
theorem Ext.spec (X : M.Ext M' g) (i) : ∃ η : M.H i →ₛₗ[g] M'.H i, IsExt η ∧ ∀ a v, X.hom a i (η v) = η (a i v) :=
  let _ := g.toAlgebra
  ⟨IsExt.of g (X.choose i), .mk, fun a v => congrArg (fun x => X.choose i ((a i).baseChange R x)) ((X.choose i).symm_apply_apply (1 ⊗ₜ v))⟩
theorem ext_iff : M.Ext M' g ↔
    ∀ i, ∃ η : M.H i →ₛₗ[g] M'.H i, IsExt η ∧ (∀ l v, M'.Z l i (η v) = η (M.Z l i v)) ∧ ∀ t v, M'.T t i (η v) = η (M.T t i v) := by
  let _ := g.toAlgebra
  refine ⟨fun X i => (X.spec i).imp fun η h => ⟨h.1, fun l => X.hom_Z l ▸ h.2 _, fun t => X.choose_spec.2 t i ▸ h.2 (M.T t)⟩, fun h => ?_⟩
  choose η h z t using h
  choose e he using id h
  have k (i) {a : Module.End B (M.H i)} {b : Module.End R (M'.H i)} (c : ∀ v, b (η i v) = η i (a v)) : (e i).conj (a.baseChange R) = b :=
    LinearMap.ext ((h i).ind (fun r v => by rw [map_smul, map_smul, c]; simp [← he]) fun _ _ a b => by simp only [map_add, a, b])
  exact ⟨e, fun l i => k i (z i l), fun l i => k i (t i l)⟩
variable (M) in
theorem Ext.refl : M.Ext M (.id B) := ext_iff.2 fun i => ⟨.id, ⟨TensorProduct.lid B (M.H i), one_smul B⟩, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Ext.trans (X : M.Ext M' g) (X' : M'.Ext M'' g') : M.Ext M'' (g'.comp g) := ext_iff.2 fun i => by
  obtain ⟨η, h, z, t⟩ := ext_iff.1 X i
  obtain ⟨η', h', z', t'⟩ := ext_iff.1 X' i
  exact (h.trans h').imp fun θ k => ⟨k.1, by simp [k.2, z, t, z', t']⟩
@[simp] theorem Ext.hom_smul (X : M.Ext M' g) (c : B) (a : M.E) : X.hom (c • a) = g c • X.hom a := funext fun i =>
  let ⟨_, h, e⟩ := X.spec i; LinearMap.ext (h.ind (by simp [e]) fun _ _ a b => by simp only [map_add, a, b])
@[simp] theorem Ext.hom_act (X : M.Ext M' g) (f) : X.hom (M.act f) = M'.act (chg g f) := by
  induction f <;> simp [*, Algebra.algebraMap_eq_smul_one]
@[simp] theorem Ext.hom_T (X : M.Ext M' g) (t) : X.hom (M.T t) = M'.T t := funext (X.choose_spec.2 t)
theorem Ext.val (X : M.Ext M' g) (v : Val ε a r) : Val (X.hom ε) (X.hom a) (g r) := by simpa [Val] using congrArg X.hom v
theorem Ext.ker [IsNoetherianRing B] (X : M.Ext M' g) (h : M.Finite) (fl : g.Flat) : M'.ker = .span R (chg g '' M.ker) := by
  classical
  refine le_antisymm (fun F (z : M'.act F = 0) => ?_) (Submodule.span_le.2 <| Set.forall_mem_image.2 fun f (z : M.act f = 0) =>
    show M'.act _ = 0 by rw [← X.hom_act, z, map_zero])
  let ev {B : Type} [CommRing B] (M : Mod B α β) (t : Σ i, M.H i) : FreeAlgebra B α →ₗ[B] M.H t.1 := ⟨⟨(M.act · t.1 t.2), by simp⟩, by simp⟩
  have key (s : Finset (Σ i, M.H i)) : F ∈ Submodule.span R (chg g '' ↑(s.inf fun t => (ev M t).ker)) := by
    induction s using Finset.induction with
    | empty =>
      clear z
      induction F using mon_ind with
      | of c w => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨mon B w, by simp, chg_mon w⟩)
      | add _ _ a b => exact add_mem a b
    | insert t s _ ih =>
      obtain ⟨η, h, c⟩ := X.spec t.1
      rw [Finset.inf_insert]
      exact h.ker fl ⟨⟨chg g, map_add _⟩, chg_smul⟩ (ev M t) (ev M' ⟨t.1, η t.2⟩) (fun f => by simp [ev, ← c]) ih (by simp [ev, z])
  obtain ⟨fin, b, h⟩ := h
  choose s hs using fun i => (fin i).fg_top
  refine Submodule.span_mono (Set.image_mono fun f m => ?_) (key ((Finset.Icc (-b) b).sigma s))
  change M.act f = 0
  funext i
  rcases lt_or_ge b |i| with l | l
  · exact LinearMap.ext fun _ => (h i l).elim _ _
  · exact LinearMap.ext_on (hs i) fun v k => Submodule.mem_finsetInf.1 m ⟨i, v⟩ (Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 (abs_le.1 l), k⟩)
theorem Ext.form [IsNoetherianRing B] (X : M.Ext M' g) (h : M.Finite) (fl : g.Flat) {u : FreeMonoid α → R'}
    (k : ∀ f, M.act f = 0 → form (g'.comp g) u f = 0) (f) : M'.act f = 0 → form g' u f = 0 :=
  fun z => (Submodule.span_le (p := (WordAlgebraLifts.form g' u).ker)).2 (Set.forall_mem_image.2 fun f z => (form_chg u f).trans (k f z)) ((X.ker h fl).le z)

end Mod

variable {y : (ℕ → B) →+* R} {s : (ℕ → R) →+* R'} {K K' : Submodule B (FreeAlgebra B α)} {f f' : ℕ → FreeAlgebra B α} {F F' : FreeAlgebra R α}
  {M : Mod B α β} {M' : Mod R α β} {M'' : Mod R' α β}

theorem Lim.const (b) : Lim y K (fun _ => b) (chg (cst y) b) := by simpa using Lim.term (y := y) (K := K) 1 b
theorem Lim.mul (h : Lim y K f F) (h' : Lim y K f' F') (two : ∀ k ∈ K, ∀ a b, a * k * b ∈ K) : Lim y K (f * f') (F * F') := by
  induction h with
  | term c b => induction h' with
    | term d b' =>
      simp only [Pi.mul_def, smul_mul_smul_comm, ← map_mul]; exact .term _ _
    | null h => rw [mul_zero]; exact .null fun m => by simpa using two _ (h m) (c m • b) 1
    | add _ _ a b => simpa only [mul_add] using a.add b
  | null h => rw [zero_mul]; exact .null fun m => by simpa using two _ (h m) 1 (f' m)
  | add _ _ a b => simpa only [add_mul] using a.add b
theorem Lim.map (h : Lim y K f F) {K' : Submodule B (FreeAlgebra B α')} (d : FreeAlgebra B α →ₗ[B] FreeAlgebra B α')
    (d' : FreeAlgebra R α →ₗ[R] FreeAlgebra R α') (e : ∀ b, d' (chg (cst y) b) = chg (cst y) (d b)) (le : ∀ k ∈ K, d k ∈ K') :
    Lim y K' (d ∘ f) (d' F) := by
  induction h with
  | term c b => simpa [Function.comp_def, e] using Lim.term (y := y) (K := K') c (d b)
  | null h => rw [map_zero]; exact .null fun m => le _ (h m)
  | add _ _ a b => simpa [Function.comp_def] using! a.add b
theorem Lim.comp (h : Lim y K f F) (g' : R →+* R') : Lim (g'.comp y) K f (chg g' F) := by
  induction h with
  | term c b => rw [chg_smul, chg_chg]; exact .term c b
  | null h => rw [map_zero]; exact .null h
  | add _ _ a b => rw [map_add]; exact a.add b
theorem Moved.comp [IsLocalRing B] (h : Moved y) (g' : R →+* R') : Moved (g'.comp y) := fun x Y k => (h x Y k).map g'

end ArtinAllFields.GaloisLifts.WordAlgebraLifts
