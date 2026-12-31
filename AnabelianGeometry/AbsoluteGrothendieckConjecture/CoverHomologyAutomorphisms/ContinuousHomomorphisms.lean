import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.CrossedHomProP.Lift
open AbsoluteGrothendieck.SecondMomentDistributions Topology
open scoped commutatorElement
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem padicHomOn_one (R : Subgroup G) (l : G → ℤ_[p]) (hl : IsHom p R l) : l 1 = 0 := by
  have h := hl.2 1 R.one_mem 1 R.one_mem
  rw [mul_one] at h
  linear_combination -h

theorem padicHomOn_pow (R : Subgroup G) (l : G → ℤ_[p]) (hl : IsHom p R l) (r : G) (hr : r ∈ R)
    (n : ℕ) : l (r ^ n) = n * l r := by
  induction n with
  | zero => simp [padicHomOn_one p R l hl]
  | succ n ih =>
    rw [pow_succ, hl.2 _ (R.pow_mem hr n) r hr, ih]
    push_cast
    ring

theorem padicHomOn_padic_power (R : Subgroup G) (l : G → ℤ_[p]) (hl : IsHom p R l)
    (e : Multiplicative ℤ_[p] →* G) (hec : Continuous e) (he : ∀ t, e t ∈ R) (t : ℤ_[p]) :
    l (e (Multiplicative.ofAdd t)) = t * l (e (Multiplicative.ofAdd 1)) := by
  have hc1 : Continuous fun z : ℤ_[p] => l (e (Multiplicative.ofAdd z)) :=
    hl.1.comp_continuous (hec.comp continuous_ofAdd) (fun z => he _)
  have hc2 : Continuous fun z : ℤ_[p] => z * l (e (Multiplicative.ofAdd 1)) :=
    continuous_id.mul continuous_const
  refine (PadicInt.denseRange_natCast (p := p)).induction_on
    (p := fun z => l (e (Multiplicative.ofAdd z)) = z * l (e (Multiplicative.ofAdd 1))) t
    (isClosed_eq hc1 hc2) ?_
  intro n
  have e1 : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
    rw [← ofAdd_nsmul, nsmul_one]
  rw [e1, map_pow, padicHomOn_pow p R l hl _ (he _) n]
end
end
end AbsoluteGrothendieck.CrossedHomProP.Lift
