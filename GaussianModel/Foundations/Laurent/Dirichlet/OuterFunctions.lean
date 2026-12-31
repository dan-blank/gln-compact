import GaussianModel.Foundations.Laurent.Dirichlet.Defs

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology Label Ser

variable {F F' : Type} [OpField F] [OpField F'] {φ : F →ₒ F'} {γ : Type*} [MulAction Sym γ] {z : γ}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {f f' k : G → ℝ} {d e e' r : ℝ}

theorem exists_power [Nominal γ] {P : Label (Ser F) G} (p : P.Poles d) (c : Continuous f) (a : P ⫫ z) :
    ∃ X : Side → Ser F, ∀ s, X s * X s.flip = 1 ∧ X s ⫫ z ∧ Above s P (X s) (s.sign * f ·) (d + 1) := by
  obtain ⟨N, b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  let A (n : ℤ) := (⌊f ·⌋) ⁻¹' {n}
  let I := Finset.Icc ⌊-N⌋ ⌊N⌋
  have m (n) : MeasurableSet (A n) := c.measurable.floor (.singleton n)
  have o {i j} (h : i ≠ j) : Disjoint (A i) (A j) := .preimage _ (by simpa)
  let X (k : ℤ) := ∑ n ∈ I, t F ^ (k * n) • P (A n)
  have inv (k) : X k * X (-k) = 1 := by
    have : ⋃ n ∈ I, A n = univ := eq_univ_of_forall fun g =>
      have := abs_le.1 (b g trivial); mem_biUnion (Finset.mem_Icc.2 ⟨Int.floor_mono this.1, Int.floor_mono this.2⟩) rfl
    rw [← P.univ, ← this, ← P.sum (fun _ _ => m _) fun _ _ _ _ => o, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i h => (Finset.sum_eq_single_of_mem i h fun j _ n => ?_).trans ?_
    · simp [P.mul (m i) (m j), (o n.symm).inter_eq]
    · simp [smul_smul, zpow_ne_zero]
  have v (k : ℤ) (h : ∀ x : ℝ, k * x - 1 ≤ k * ⌊x⌋) (s) : Above s P (X k) (k * f ·) (d + 1) := fun B r l => by
    by_cases mb : MeasurableSet B; swap; · simp [P.junk mb]
    rw [s.eq_mul (.sum_right _ _ _ fun _ _ => .smul_right (P.commute_apply ..) _), Finset.mul_sum]
    refine sum_mem fun n _ => ?_
    rw [mul_smul_comm, P.mul mb (m n)]
    obtain e | ⟨g, i, rfl⟩ := (B ∩ A n).eq_empty_or_nonempty
    exacts [by simp [e], Val.mono (Val.zpow_smul (p _)) (by push_cast; linarith [h (f g), l g i])]
  have x (k) : X k ⫫ z := by unfold X; apart
  refine ⟨fun | .left => X 1 | .right => X (-1), ?_⟩
  rintro (_ | _)
  exacts [⟨inv 1, x _, by simpa using v 1 (by simp [le_of_lt]) _⟩, ⟨inv (-1), x _, by simpa using v (-1) (fun x => by push_cast; linarith [Int.floor_le x]) _⟩]

theorem Above.exists_val {s P} {X : Ser F} (h : Above s P X f e) (c : Continuous f) : ∃ r, X ∈ Val r :=
  let ⟨_, l⟩ := (isCompact_range c).bddBelow; ⟨_, h.val fun g => l ⟨g, rfl⟩⟩

namespace Disc
variable {𝒟 : Disc F G} {a b a' b' : Frame} {Θ Θ' : Side → Ser (Ser F)} {p q : Point φ} {s : Side} {X X' : Ser (Ser F)} {A A' : Set G}

variable (𝒟) in
theorem exists_outer [Nominal γ] (c : Continuous f) (ab : a ⫫ b) (h : (a, b) ⫫ z) : ∃ Θ, 𝒟.IsOuter f a b Θ ∧ Θ ⫫ z := by
  obtain ⟨x, y⟩ := prod_apart.1 h
  obtain ⟨X, k⟩ := exists_power (z := z) (𝒟.poles_edge a b) c (by apart)
  choose r v using fun s => (k s).2.2.exists_val (by fun_prop)
  obtain ⟨Θ, Θ', o, u, w, -, -, i, j⟩ := Ser.exists_outer (v .left) (v .right) (k .left).1 (k .right).1 (k _).2.1
  have (s) {U} (u : U ∈ Val 0) : Above s (𝒟.edge a b) (s.mul (X s) U) (s.sign * f ·) (3 * 𝒟.D) :=
    ((k s).2.2.mul (d := 0) (by simpa)).mono fun _ => by linarith [𝒟.one_le]
  have e : X .left * X .right = 1 := (k .left).1
  refine ⟨fun | .left => Θ | .right => Θ', ⟨c, ab, o, ?_⟩, pi_apart.2 ?_⟩ <;> rintro (_ | _)
  exacts [by simpa [← mul_assoc, e] using this .left w, by simpa [mul_assoc, e] using this .right u, i, j]

namespace IsOuter
variable (o : 𝒟.IsOuter f a b Θ)
include o

theorem mem (s) : ∃ r, Θ s ∈ Val₂ 0 r := by cases s; exacts [o.outer.mem, o.outer.inv_mem]
theorem plane (s) : Θ s ∈ plane F := (o.mem s).elim fun _ => Val₂.plane

theorem inv (l : q.n < p.n) (s) : ev p q (Θ s) * ev p q (Θ s.flip) = 1 := by
  rw [← ev_mul l (o.plane _) (o.plane _)]; cases s <;> simp [Side.flip, o.outer.mul_inv, o.outer.inv_mul]

theorem cancel (l : q.n < p.n) (s : Side) (Z) : s.mul (ev p q (Θ s)) (s.mul (ev p q (Θ s.flip)) Z) = Z := by
  have := o.inv l .left
  rw [← s.assoc]; cases s <;> simp_all [Side.flip]

theorem val (h : ∀ g, r ≤ s.sign * f g) : Θ s ∈ Val₂ 0 (r - 3 * 𝒟.D) :=
  (o.mem s).elim fun _ k => mem_val₂.2 ⟨(o.above s).val h, (mem_val₂.1 k).2⟩

end IsOuter

variable (𝒟) in
def box (a b a' b' : Frame) (A A' : Set G) : Ser (Ser F) := mulVar (𝒟.Y a a' A) * Ser.map C (𝒟.Y b' b A')

theorem box_val : 𝒟.box a b a' b' A A' ∈ Val₂ (-𝒟.D + 0) (-𝒟.D + -𝒟.D) :=
  Val₂.mul (Val₂.mulVar (𝒟.poles.val ..)) (Val₂.map_C (𝒟.poles.val ..))

theorem _root_.GaussianFoundations.Laurent.Dirichlet.Side.val₂ (s : Side) (h : X ∈ Val₂ d r) (k : X' ∈ Val₂ e e') : s.mul X X' ∈ Val₂ (d + e) (r + e') := by
  cases s; exacts [Val₂.mul h k, Val₂.mono (Val₂.mul k h)]

theorem _root_.GaussianFoundations.Laurent.Dirichlet.Side.ev (s : Side) (l : q.n < p.n) (h : X ∈ Val₂ d r) (k : X' ∈ Val₂ e e') :
    ev p q (s.mul X X') = s.mul (ev p q X) (ev p q X') := by
  cases s <;> apply ev_mul l <;> in_plane

variable (𝒟) in
structure Analytic (s : Side) (a b : Frame) (X : Ser (Ser F)) (f : G → ℝ) (d e : ℝ) : Prop where
  pole : ∃ r, X ∈ Val₂ (-d) r
  above : Above s (𝒟.edge a b) X f e

namespace Analytic

theorem mul (h : 𝒟.Analytic s a b X f 0 (3 * 𝒟.D)) (o : 𝒟.IsOuter f' a' b' Θ') (c : Continuous f) (ab : a ⫫ b) (x : (a, b, X) ⫫ (a', b'))
    (w : ∀ x ∈ A, ∀ y ∈ A', ∀ g, k (x * g * y) ≤ f (x * g * y) + s.sign * f' g) :
    𝒟.Analytic s a b (s.mul (𝒟.box a b a' b' A A') (s.mul X (Θ' s))) k 𝒟.D (10 * 𝒟.D) := by
  obtain ⟨_, u⟩ := h.pole
  obtain ⟨_, v⟩ := o.mem s
  simp only [prod_apart, apart_prod] at x
  casesm* _ ∧ _
  exact ⟨⟨_, Val₂.mono (s.val₂ box_val (s.val₂ u v)) (by simp) le_rfl⟩,
    ((square_of_iso 𝒟.isIso_edge ab o.frames (by apart)).above h.above (o.above s) c (o.continuous.const_mul _) (by apart) (𝒟.poles_edge a b)
      (𝒟.poles.image scales_mulVar a a') (𝒟.poles.map C b' b) w).mono fun _ => by linarith⟩

theorem val (h : 𝒟.Analytic s a b X (fun _ => r) d e) : X ∈ Val₂ (-d) (r - e) :=
  h.pole.elim fun _ v => mem_val₂.2 ⟨h.above.val fun _ => le_rfl, (mem_val₂.1 v).2⟩

end Analytic
end Disc
end GaussianFoundations.Laurent.Dirichlet
