import GaussianModel.Arakelov.ThetaMultipliers.KanExtension.Limit

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta
open CategoryTheory Pres Filter
open scoped Classical

variable {G A B C D Λ : Type} [AddCommGroup G] [Ring A] [Ring B] [Ring C] [Ring D] [Ring Λ]
  {𝒜 : Graded G A} {𝒯 : Graded G B} {r : ℕ} {ξ : 𝒯.Axes r} {𝒞 : Graded G C} {𝒟 : Graded G D} {a b c d : G}

structure Into.IsLinear (φ : 𝒞 →ᵍ 𝒜) (V : 𝒞.Mod Λ) (a : G) (U : Set G) (F : ∀ b, A → V b) : Prop where
  add {b f g} : b - a ∈ U → f ∈ 𝒜.deg (b - a) → g ∈ 𝒜.deg (b - a) → F b (f + g) = F b f + F b g
  mul {b c f t} : b - a ∈ U → c - a ∈ U → f ∈ 𝒜.deg (b - a) → t ∈ 𝒞.deg (c - b) → F c (f * φ t) = V.act b c t (F b f)

structure Into.IsNarrow (φ : 𝒞 →ᵍ 𝒜) (𝓕 : Filter G) : Prop where
  central (t f) : Commute (φ t) f
  zero : pure 0 ≤ 𝓕
  add : Tendsto (fun p : G × G => p.1 + p.2) (𝓕 ×ˢ 𝓕) 𝓕
  generate {U} : U ∈ 𝓕 → ∀ e, 𝒜.deg e ≤ .closure {g | ∃ d ∈ U, ∃ f ∈ 𝒜.deg d, ∃ t ∈ 𝒞.deg (e - d), f * φ t = g}
  extend {U} : U ∈ 𝓕 → ∀ {Λ : Type} [Ring Λ] {V : 𝒞.Mod Λ} {a F}, φ.IsLinear V a U F →
    ∃ F', φ.IsLinear V a .univ F' ∧ ∀ᶠ d in 𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), F' b f = F b f

namespace Into
variable {φ : 𝒞 →ᵍ 𝒜} {𝓕 : Filter G} {V : 𝒞.Mod Λ} {F F' : ∀ b, A → V b} {U : Set G}

theorem IsNarrow.induction (h : φ.IsNarrow 𝓕) {p : ∀ b, A → Prop} (base : ∀ᶠ d in 𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), p b f)
    (add : ∀ b f g, f ∈ 𝒜.deg (b - a) → g ∈ 𝒜.deg (b - a) → p b f → p b g → p b (f + g))
    (mul : ∀ b c f t, f ∈ 𝒜.deg (b - a) → t ∈ 𝒞.deg (c - b) → p b f → p c (f * φ t)) (b) : ∀ f ∈ 𝒜.deg (b - a), p b f := by
  intro f m
  have := h.generate base _ m
  suffices f ∈ 𝒜.deg (b - a) ∧ p b f from this.2
  have key {d} (u : ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), p b f) {f t} (v : f ∈ 𝒜.deg d) (w : t ∈ 𝒞.deg (b - a - d)) :
      f * φ t ∈ 𝒜.deg (b - a) ∧ p b (f * φ t) :=
    ⟨Graded.mul_mem v (φ.mem w), mul (a + d) _ _ _ (Graded.cast v) (Graded.cast w) (u _ (by simp) _ (Graded.cast v))⟩
  clear m
  induction this using AddSubgroup.closure_induction'' with
  | mem _ m => obtain ⟨d, u, f, v, t, w, rfl⟩ := m; exact key u v w
  | neg_mem _ m => obtain ⟨d, u, f, v, t, w, rfl⟩ := m; simpa only [neg_mul] using key u (neg_mem v) w
  | zero => simpa only [zero_mul] using key (h.zero base) (zero_mem _) (zero_mem _)
  | add _ _ _ _ u v => exact ⟨add_mem u.1 v.1, add _ _ _ u.1 v.1 u.2 v.2⟩

theorem IsNarrow.ext (h : φ.IsNarrow 𝓕) (p : φ.IsLinear V a .univ F) (q : φ.IsLinear V a .univ F')
    (e : ∀ᶠ d in 𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), F b f = F' b f) : ∀ b, ∀ f ∈ 𝒜.deg (b - a), F b f = F' b f :=
  h.induction e (fun _ _ _ u v e e' => by rw [p.add trivial u v, q.add trivial u v, e, e'])
    fun _ _ _ _ u v e => by rw [p.mul trivial trivial u v, q.mul trivial trivial u v, e]

end Into

variable (𝒞 𝒯) in
structure Monomials where
  ring : C →+* Subring.center B
  mem {a : G} {t : C} : t ∈ 𝒞.deg a → (ring t).1 ∈ 𝒯.deg a

namespace Steps
variable {θ : 𝒯 →ᵍ 𝒟} {E : 𝒟.Mod Λ} (Φ : Steps ξ θ E) (𝒢 : Probes ξ) (X : Pres ξ) (η : Monomials 𝒯 𝒞) {P Q : Pres ξ} {f g : A}

abbrev toric : 𝒞.Mod Λ := .of (Φ.Kan 𝒢 <| X.twist ·) (fun a b t h => Φ.push 𝒢 (X.scalar a b _ (η.mem h)))
  (fun _ _ m => (congrArg (Φ.push 𝒢 · m) (hom_ext (by simp))).trans (Φ.push_id m))
  (fun _ _ _ _ _ _ m => (congrArg (Φ.push 𝒢 · m) (hom_ext (by simp))).trans (Φ.push_add ..))
  fun _ _ _ _ _ _ _ _ m => (Φ.push_push ..).trans (congrArg (Φ.push 𝒢 · m) (hom_ext (by simp)))

variable (𝒜) in
structure Whole where
  {φ : 𝒞 →ᵍ 𝒜}
  ψ : 𝒜 →ᵍ 𝒟
  {𝓕 : Filter G}
  narrow : φ.IsNarrow 𝓕
  opens : ∀ {P}, 𝒢.good P → ∀ᶠ d in 𝓕, 𝒢.good (P.twist d)
  agree (t) : ψ (φ t) = θ (η.ring t)
  commute : ∀ {d e f t}, f ∈ 𝒜.deg d → t ∈ 𝒯.deg e → Commute (ψ f) (θ t)
  mem : ∀ {P : Pres ξ} {k d f}, f ∈ 𝒜.deg d → k ∈ Φ.obj P → (fun i => E.act _ _ (ψ f) (k i)) ∈ Φ.obj (P.twist d)

namespace Whole
variable {Φ 𝒢 X η} (W : Φ.Whole 𝒜 𝒢 η)

variable (P d f) in
def mul : Φ.obj P →ₗ[Λ] Φ.obj (P.twist d) :=
  if h : f ∈ 𝒜.deg d then (LinearMap.pi fun i => E.act _ _ (W.ψ f) ∘ₗ .proj i).restrict fun _ => W.mem h else 0

theorem mul_apply (h : f ∈ 𝒜.deg d) (k i) : (W.mul d P f k).1 i = E.act _ _ (W.ψ f) (k.1 i) := by rw [mul, dite_eq_left h]; rfl

theorem map_mul (h : f ∈ 𝒜.deg d) (u : P.twist d ⟶ Q) (k j) :
    (Φ.map u (W.mul d P f k)).1 j = ∑ i, E.act _ _ (W.ψ f * θ (val u i j)) (k.1 i) :=
  (mat_apply ..).trans (Finset.sum_congr rfl fun i _ => (congrArg _ (W.mul_apply h k i)).trans (E.act_act (Graded.cast (W.ψ.mem h)) (θ.mem (maps_val u i j)) _))

theorem mul_map (u : P ⟶ Q) (k) : W.mul d Q f (Φ.map u k) = Φ.map (twistMap u d) (W.mul d P f k) := by
  by_cases h : f ∈ 𝒜.deg d; swap; simp [mul, h]
  ext j
  rw [W.map_mul h, W.mul_apply h, coe_map, mat_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (E.act_act (θ.mem (maps_val u i j)) (Graded.cast (W.ψ.mem h)) _).trans
    (congrArg (E.act _ _ · _) (W.commute h (maps_val u i j)).symm)

def times (u : P ⟶ X.twist a) (b : G) (f : A) : Φ.obj P →ₗ[Λ] Φ.Kan 𝒢 (X.twist b) := Φ.cls 𝒢 (move u b) ∘ₗ W.mul _ P f

theorem times_comp (p : 𝒢.good (P.twist (b - a))) (q : 𝒢.good (Q.twist (b - a))) (v : P ⟶ Q) (u : Q ⟶ X.twist a) (k) :
    W.times (v ≫ u) b f k = W.times u b f (Φ.map v k) := by
  simp only [times, LinearMap.comp_apply]; rw [mul_map, ← Φ.cls_comp p q]; rfl

theorem times_congr (p : 𝒢.good P) (q : 𝒢.good Q) {u : P ⟶ X.twist a} {v : Q ⟶ X.twist a} {k l} (e : Φ.cls 𝒢 u k = Φ.cls 𝒢 v l) :
    ∀ᶠ d in W.𝓕, ∀ b, b - a = d → ∀ f, W.times u b f k = W.times v b f l := by
  have s := 𝒢.sum p q
  obtain ⟨T, t, w, z, h, n, m⟩ := (Φ.cls_eq_zero s (g := desc u v) (k := Φ.map (pair (𝟙 _) 0) k - Φ.map (pair 0 (𝟙 _)) l)).1
    (by rw [_root_.map_sub, ← Φ.cls_comp p s, ← Φ.cls_comp q s]; simp [e])
  filter_upwards [W.opens p, W.opens q, W.opens t]
  rintro _ p q t b rfl f
  rw [show u = (pair (𝟙 _) 0 ≫ w) ≫ z by simp [h], show v = (pair 0 (𝟙 _) ≫ w) ≫ z by simp [h], W.times_comp p t, W.times_comp q t,
    ← sub_eq_zero, ← _root_.map_sub, ← map_map, ← map_map, ← _root_.map_sub, ← m, times, LinearMap.comp_apply, mul_map]
  have := null_twist (d := b - a) (c := (X.twist b).src) (isNull_incl z) fun _ => by dsimp; abel
  exact Φ.cls_rel (Φ.map_mem_rel (f := twistMap (incl z) (b - a)) (g := move z b) this _)

theorem isLinear_times (u : P ⟶ X.twist a) (k) : W.φ.IsLinear (Φ.toric 𝒢 X η) a {d | 𝒢.good (P.twist d)} (W.times u · · k) where
  add {b f g} _ p q := .trans (congrArg (Φ.cls 𝒢 _) <| by
    ext i
    simp [W.mul_apply p, W.mul_apply q, W.mul_apply (add_mem p q), E.act_add (a := P.src i) (b := b - a + P.src i) (Graded.cast (W.ψ.mem p)) (Graded.cast (W.ψ.mem q))])
    (LinearMap.map_add _ (W.mul _ P f k) (W.mul _ P g k))
  mul {b c f t} p q h m := by
    have n : (η.ring t).1 ∈ 𝒯.deg (c - a - (b - a)) := η.mem (Graded.cast m)
    have e : move u b ≫ X.scalar b c _ (η.mem m) = P.scalar _ _ _ n ≫ move u c := hom_ext (by ext; simpa using Subring.mem_center_iff.1 (η.ring t).2 _)
    simp only [dite_eq_left m, times, LinearMap.comp_apply, push_cls]
    rw [e, Φ.cls_comp p q]
    congr 1; ext j
    rw [W.map_mul h, W.mul_apply (Graded.mul_mem h (W.φ.mem m)), Fintype.sum_eq_single j] <;> simp +contextual [W.agree]

theorem exists_act (m : Φ.Kan 𝒢 (X.twist a)) : ∃ F, W.φ.IsLinear (Φ.toric 𝒢 X η) a .univ F ∧ ∀ P, 𝒢.good P → ∀ (u : P ⟶ _) k, Φ.cls 𝒢 u k = m →
    ∀ᶠ d in W.𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), F b f = W.times u b f k := by
  obtain ⟨P, p, u, k, rfl⟩ := Φ.exists_cls m
  obtain ⟨F, l, e⟩ := W.narrow.extend (W.opens p) (W.isLinear_times u k)
  exact ⟨F, l, fun Q q v n h => (e.and (W.times_congr p q h.symm)).mono fun _ h b e f m => (h.1 b e f m).trans (h.2 b e f)⟩

def act (m : Φ.Kan 𝒢 (X.twist a)) : ∀ b, A → Φ.Kan 𝒢 (X.twist b) := (W.exists_act m).choose

theorem isLinear_act (m : Φ.Kan 𝒢 (X.twist a)) : W.φ.IsLinear (Φ.toric 𝒢 X η) a .univ (W.act m) := (W.exists_act m).choose_spec.1

theorem act_cls (p : 𝒢.good P) (u : P ⟶ X.twist a) (k) :
    ∀ᶠ d in W.𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), W.act (Φ.cls 𝒢 u k) b f = W.times u b f k := (W.exists_act _).choose_spec.2 P p u k rfl

attribute [irreducible] act

theorem smul_add_act (s : Λ) (m n : Φ.Kan 𝒢 (X.twist a)) : ∀ b, ∀ f ∈ 𝒜.deg (b - a), W.act (s • m + n) b f = s • W.act m b f + W.act n b f := by
  refine W.narrow.ext (W.isLinear_act _) ⟨fun u p q => ?_, fun u v p q => ?_⟩ ?_
  · simp only [(W.isLinear_act _).add u p q, smul_add]; abel
  · rw [(W.isLinear_act _).mul u v p q, (W.isLinear_act _).mul u v p q, LinearMap.map_add, LinearMap.map_smul]
  obtain ⟨P, p, u, k, l, rfl, rfl⟩ := Φ.exists_cls₂ m n
  filter_upwards [W.act_cls p u k, W.act_cls p u l, W.act_cls p u (s • k + l)] with _ x y z b e f h
  simpa [x b e f h, y b e f h] using z b e f h

theorem add_act (h : f ∈ 𝒜.deg (b - a)) (m n : Φ.Kan 𝒢 (X.twist a)) : W.act (m + n) b f = W.act m b f + W.act n b f := by
  simpa using W.smul_add_act 1 m n b f h

end Whole
end Steps
end Arakelov.Theta
