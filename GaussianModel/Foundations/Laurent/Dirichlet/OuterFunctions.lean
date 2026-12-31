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

end Disc
end GaussianFoundations.Laurent.Dirichlet
