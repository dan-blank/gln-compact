import GaussianModel.Foundations.Laurent.Dirichlet.OuterFunctions
import GaussianModel.Foundations.Laurent.Dirichlet.Riesz
import GaussianModel.Foundations.Laurent.Statements

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology MeasureTheory Label Ser

variable {F F' : Type} [OpField F] [OpField F'] {φ : F →ₒ F'} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  {f f' k : G → ℝ} {r : ℝ} {a b a' b' : Frame} {Θ Θ' Θ'' : Side → Ser (Ser F)} {s : Side} {A A' B B' : Set G} {x y : G}

def balls (g : G) : Filter (Set G) := (𝓝 g).smallSets ⊓ 𝓟 {B | IsOpen B ∧ g ∈ B}

instance (g : G) : (balls g).NeBot := frequently_iff_neBot.1 (frequently_smallSets.2 fun _ => mem_nhds_iff.1)

omit [Group G] [MeasurableSpace G] [CGroup G] in
theorem in_balls {g} (o : IsOpen A) (m : g ∈ A) : ∀ᶠ B in balls g, B ⊆ A ∧ IsOpen B ∧ g ∈ B :=
  eventually_inf_principal.2 ((eventually_smallSets_subset.2 (o.mem_nhds m)).mono fun _ => .intro)

namespace Disc
variable (𝒟 : Disc F G) (p q : Point φ)

structure Harmonic (ν : Measure G) : Prop extends Central ν where
  lt : q.n < p.n
  above : ∀ {f a b Θ}, 𝒟.IsOuter f a b Θ → ∀ s, Above s (𝒟.c p q a b) (ev p q (Θ s)) (fun g => s.sign * (q.n * ∫ x, f (x * g) ∂ν)) (600 * 𝒟.D * p.n)

def height (a b : Frame) (Θ : Side → Ser (Ser F)) (s : Side) (B : Set G) : ℝ := vl (s.mul (𝒟.c p q a b B) (ev p q (Θ s)))

variable {𝒟 p q} (l : q.n < p.n)
include l

variable [𝒟.HasEquivalentFibres]

namespace IsOuter
variable (o : 𝒟.IsOuter f a b Θ)
include o

theorem mem_iff (u : IsOpen B ∧ x ∈ B) : s.mul (𝒟.c p q a b B) (ev p q (Θ s)) ∈ Val r ↔ r ≤ 𝒟.height p q a b Θ s B := by
  obtain ⟨_, v⟩ := exists_val (ev_series (p := p) (q := q) (o.plane s))
  refine mem_val_iff_le_vl (Val.series (s.val (𝒟.poles_c p q a b B) v le_rfl)) fun e => 𝒟.c_ne_zero p q o.frames u.1 ⟨x, u.2⟩ ?_
  rw [← s.mul_one (𝒟.c p q a b B), ← o.cancel l s 1, ← s.assoc, e, s.zero_mul]

theorem mem_height (u : IsOpen B ∧ x ∈ B) (s : Side) : s.mul (𝒟.c p q a b B) (ev p q (Θ s)) ∈ Val (𝒟.height p q a b Θ s B) := (o.mem_iff l u).2 le_rfl

theorem height_le (u : IsOpen B ∧ x ∈ B) : 𝒟.height p q a b Θ .left B + 𝒟.height p q a b Θ .right B ≤ 0 := not_lt.1 fun h => by
  have := Val.mul (o.mem_height l u .left) (o.mem_height l u .right)
  erw [mul_assoc, show _ * (ev p q _ * _) = _ from o.cancel l .left (𝒟.c p q a b B), idem] at this
  exact 𝒟.c_ne_zero p q o.frames u.1 ⟨x, u.2⟩ (Val.idem_eq_zero this (idem ..) h)

variable [Gauss]

end IsOuter

end Disc
end GaussianFoundations.Laurent.Dirichlet
