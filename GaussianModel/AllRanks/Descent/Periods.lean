import GaussianModel.MaassForms.Descent.Main
import GaussianModel.MaassForms.Descent.Separation.AsymptoticPoints

noncomputable section
namespace Grand.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Descent Filter Topology HaarGroup

variable {Ω Ω' k₀ F : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] [Tensor k₀] [Tensor F] {G : HaarGroup} {P P' ι : Type}
  [MulAction G P] [Points G P] [MulAction G P'] [Points G P'] [Finite ι] {C : Curve Ω G P} {C' : Curve Ω' G P'} {v : C.Var} {v' : C'.Var}
  {A B : Ω.Sub ι} {x : P} {g : G}

theorem eq_of_frequently (a : v.field A) (b : v.field B) (h : ∀ ε > 0, ∃ᶠ y in far G P, dist (v.val y A) (v.val y B) ≤ ε) : A = B :=
  eq_of_forall_dist_le fun ε p => isClosed_Iic.mem_of_frequently_of_tendsto (h ε p) (v.tendsto_dist_val a b)

theorem eq_of_orbit (a : v.field A) (b : v.field B) (x : P) (h : ∀ g : G, v.val (g • x) A = v.val (g • x) B) : A = B :=
  eq_of_frequently a b fun ε p => (Points.unbounded x).mono (by rintro _ ⟨g, rfl⟩; simp [h, p.le])

variable (v A) in
def periods : Subgroup G where
  carrier := {g | ∀ y, v.val (g • y) A = v.val y A}
  mul_mem' a b y := by rw [mul_smul, a, b]
  one_mem' := by simp
  inv_mem' a y := by rw [← a, smul_inv_smul]

theorem mem_periods (a : v.field A) : g ∈ periods v A ↔ v.tr g A = A :=
  ⟨fun h => (h v.pt).trans (v.val_pt a), fun h y => by rw [← v.val_tr g y a, h]⟩

theorem isClosed_periods (a : v.field A) : IsClosed (periods v A : Set G) := by
  change IsClosed {g : G | ∀ y, v.val (g • y) A = v.val y A}
  rw [Set.ofPred_forall]; exact isClosed_iInter fun y => isClosed_eq (v.continuous_val a y) continuous_const

theorem eventually_lt_dist (a : v.field A) (n : ¬v.const A) {X} (c : v.const X) : ∃ ε > 0, ∀ᶠ y in far G P, ε < dist (v.val y A) X := by
  have p : 0 < dist A X := dist_pos.2 fun e => n (e ▸ c)
  exact ⟨_, half_pos p, by simpa only [v.val_const _ c] using (v.tendsto_dist_val a (v.const_le c)).eventually_const_lt (half_lt_self p)⟩

theorem eventually_notMem_periods (a : v.field A) (n : ¬v.const A) (r : v.Rational x) : ∀ᶠ g in farAt G x, g ∉ periods v A := by
  obtain ⟨ε, p, h⟩ := eventually_lt_dist a n (v.const_val r a)
  exact ((tendsto_farAt x).eventually h).mono fun g h m => by rw [m, dist_self] at h; exact p.not_gt h

theorem _root_.Maass.Descent.HalfOscillationLe.hom {l : G.Level G} {α c} (h : HalfOscillationLe v A α c) (ρ : v.Hom v' l) (a : v.Subbundle₃ A) (p : 0 < α.mass) :
    HalfOscillationLe v' (ρ.emb A) (l.profile α) (l.scale * c) := by
  have s := l.scale_pos
  refine .of_sections ((ρ.subbundle_emb_iff a.1).2 a) (by simpa [s]) 0 (frequently_atTop.2 fun w => ?_)
  obtain ⟨T, m, T', m', wide, maps, o, o'⟩ := ρ.exists_frame A (max 1 (w / l.scale))
  refine ⟨T'.width, maps.width ▸ (div_le_iff₀' s).1 (le_of_max_le_right wide), fun η e =>
    ⟨T', m', rfl, ρ.emb.on a.1 o', _, v'.const_Γ T' (ρ.emb A), by simp, le_add_of_le_of_nonneg ?_ e.le⟩⟩
  rw [Frame.jets, ρ.Γ_eq m m' maps ⟨a.1, o⟩ o', ← maps.mark (v.field_K m) a.1, ρ.emb.exc_apply_apply (v.const_le (v.const_Γ ..)) (Morphisms.field_mark v m a.1 α),
    ← div_le_iff₀' s, div_div, ← maps.unit (v.field_K m) (one_pos.trans_le (le_of_max_le_left wide))]
  exact h T m o

theorem tendsto_profile_thin (e : G ≃ₜ* G) {t : ℝ} (p : 0 < t) : Tendsto (Level.ofEquiv e t p).profile (thin G) (thin G) := fun s h => by
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  refine eventually_thin.2 ⟨e.symm ⁻¹' V, (map_continuous e.symm).tendsto' _ _ (map_one _) n, δ / t, by positivity, fun α a s l => h _ ?_ (fun g m => ?_) fun g => ?_⟩
  · rw [← Divisor.mass_pos] at a ⊢; simpa [Level.scale_pos]
  · simpa using s (show α (e g) ≠ 0 by simpa [p.ne'] using m)
  · simpa using (le_div_iff₀' p).1 (l _)

theorem _root_.Maass.Descent.IsCoordinate.hom {j : SitedFieldEmbedding k₀ Ω} {j' : SitedFieldEmbedding k₀ Ω'} {φ x'} {A : ℤ → Ω.Sub ι} {b} (h : IsCoordinate v j φ x A b) {e : G ≃ₜ* G} {t p}
    (ρ : v.Hom v' (.ofEquiv e t p)) (far : Tendsto e (farAt G x') (farAt G x)) (r : v.Rational x) (c : ∀ X : k₀.Sub ι, v.const (j X) ∧ ρ.emb (j X) = j' X)
    (val : ∀ A : Ω.Sub ι, v.field A → v'.val x' (ρ.emb A) = ρ.emb (v.val x A)) : IsCoordinate v' j' φ x' (fun n => ρ.emb (A n)) fun g => b (e g) where
  reads n := ⟨ρ.field (h.bdl n).1, ((h.reads n).tendsto.comp far).congr fun g => by
    have a := (h.bdl n).1
    rw [← v'.val_tr g x' (ρ.field a), ρ.tr_eq trivial a, val _ (v.field_tr _ a), v.val_tr _ _ a, ← (c _).2,
      ρ.emb.dist_eq (v.const_le (v.const_val (r.smul _) a)) (v.const_le (c _).1)]; rfl⟩
  bdl n := (ρ.subbundle_emb_iff (h.bdl n).1).2 (h.bdl n)
  ht_le := h.ht_le.elim fun c l => ⟨(Level.ofEquiv e t p).scale * c, fun n => by
    rw [ρ.ht_eq (h.bdl n).1, mul_assoc]; exact mul_le_mul_of_nonneg_left (l n) (Level.scale_pos _).le⟩
  equicontinuous := (equicontinuous_iff fun n => (ρ.subbundle_emb_iff (h.bdl n).1).2 (h.bdl n)).2 fun ε q =>
    ((tendsto_profile_thin e.symm (inv_pos.2 p)).eventually (((equicontinuous_iff fun n => h.bdl n).1 h.equicontinuous ε q).and thin_mass_pos)).mono fun α k n => by
      have := (k.1 n).hom ρ (h.bdl n) k.2
      rwa [mul_left_comm, ← Level.mass_profile, show (Level.ofEquiv e t p).profile ((Level.ofEquiv e.symm t⁻¹ (inv_pos.2 p)).profile α) = α by ext; simp [p.ne']] at this

end Grand.Descent
