import Mathlib
section

open MeasureTheory Set Function
set_option linter.style.haveILetI false
namespace UnitaryTraceComparison.G1

theorem equivChoice {Γ Y Z : Type*} [Group Γ] [MulAction Γ Y] [MulAction Γ Z] (R : Y → Z → Prop)
    (ex : ∀ y, ∃ z, R y z) (eq : ∀ (g : Γ) y z, R y z → R (g • y) (g • z))
    (st : ∀ (g : Γ) y z, R y z → g • y = y → g • z = z) :
    ∃ c : Y → Z, (∀ y, R y (c y)) ∧ ∀ (g : Γ) y, c (g • y) = g • c y := by
  choose c0 h0 using ex
  let r : Y → Y := fun y => (Quotient.mk (MulAction.orbitRel Γ Y) y).out
  have hr : ∀ y, ∃ g : Γ, g • r y = y := fun y => by
    have : (MulAction.orbitRel Γ Y) y (r y) := Quotient.exact (Quotient.out_eq _).symm
    exact this
  choose a ha using hr
  refine ⟨fun y => a y • c0 (r y), fun y => by simpa [ha] using eq (a y) _ _ (h0 (r y)), fun g y => ?_⟩
  have e : r (g • y) = r y := by
    have : Quotient.mk (MulAction.orbitRel Γ Y) (g • y) = Quotient.mk _ y :=
      Quotient.sound (MulAction.mem_orbit y g)
    simp only [r, this]
  have h1 := ha (g • y)
  rw [e] at h1
  have h2 := st ((a (g • y))⁻¹ * g * a y) _ _ (h0 (r y))
    (by rw [mul_smul, mul_smul, ha, inv_smul_eq_iff, h1])
  simp only [e]
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h2
  exact h2.symm

end UnitaryTraceComparison.G1
end
section

open MeasureTheory Set Function
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.G1
section
variable {Γ H : Type} [Group Γ] [StarMul Γ] [Group H] (ρ : Γ →* H) (dg : H → H) (φ : H → ℂ) (Ψ : H → H → ℂ)

@[reducible] def act : MulAction Γ H := MulAction.compHom H ρ
variable (Γ) in
def P : Type := {p : Γ × Γ // star p.1 = p.1 ∧ star p.2 * p.1 * p.2 = p.1}
instance : MulAction Γ (P Γ) where
  smul b p := ⟨((star b)⁻¹ * p.1.1 * b⁻¹, b * p.1.2 * b⁻¹), by
    simp [star_mul, p.2.1, mul_assoc], by
    have := p.2.2
    simp only [star_mul, star_inv]
    calc _ = (star b)⁻¹ * (star p.1.2 * p.1.1 * p.1.2) * b⁻¹ := by group
      _ = _ := by rw [this]⟩
  one_smul p := Subtype.ext (by show (_, _) = _; simp)
  mul_smul a b p := Subtype.ext (by
    show (_, _) = ((star a)⁻¹ * ((star b)⁻¹ * p.1.1 * b⁻¹) * a⁻¹, a * (b * p.1.2 * b⁻¹) * a⁻¹)
    simp [star_mul, mul_assoc])
structure R (γ D : Γ) (k : H) : Prop where
  c1 : ∀ c, c * γ = γ * c → c * D = D * c
  c2 : ∀ c, c * γ = γ * c → ρ c * k = k * ρ c
  tw : ∀ u, star γ * u * γ = u → star D * u * γ = u * D
  ev : ∀ h, star h = h → star γ * h * γ = h → ∀ x,
    φ (dg (k * x) * ρ (h * D) * (k * x)) = Ψ (dg x * ρ h * x) (x⁻¹ * ρ γ * x)

variable {ρ dg φ Ψ}
theorem R.conj (dm : ∀ x y, dg (x * y) = dg y * dg x) (dr : ∀ b, dg (ρ b) = ρ (star b)) {γ D : Γ} {k : H}
    (r : R ρ dg φ Ψ γ D k) (b : Γ) : R ρ dg φ Ψ (b * γ * b⁻¹) (b * D * b⁻¹) (ρ b * k * (ρ b)⁻¹) := by
  have cc : ∀ c, c * (b * γ * b⁻¹) = b * γ * b⁻¹ * c → b⁻¹ * c * b * γ = γ * (b⁻¹ * c * b) := fun c h => by
    calc _ = b⁻¹ * (c * (b * γ * b⁻¹)) * b := by group
      _ = _ := by rw [h]; group
  have uu : ∀ u, star (b * γ * b⁻¹) * u * (b * γ * b⁻¹) = u →
      star γ * (star b * u * b) * γ = star b * u * b := fun u h => by
    simp only [star_mul, star_inv] at h
    calc _ = star b * ((star b)⁻¹ * (star γ * star b) * u * (b * γ * b⁻¹)) * b := by group
      _ = _ := by rw [h]
  refine ⟨fun c h => ?_, fun c h => ?_, fun u h => ?_, fun h h1 h2 x => ?_⟩
  · calc _ = b * (b⁻¹ * c * b * D) * b⁻¹ := by group
      _ = _ := by rw [r.c1 _ (cc c h)]; group
  · calc _ = ρ b * (ρ (b⁻¹ * c * b) * k) * (ρ b)⁻¹ := by simp only [map_mul, map_inv]; group
      _ = _ := by rw [r.c2 _ (cc c h)]; simp only [map_mul, map_inv]; group
  · simp only [star_mul, star_inv]
    calc _ = (star b)⁻¹ * (star D * (star b * u * b) * γ) * b⁻¹ := by group
      _ = _ := by rw [r.tw _ (uu u h)]; group
  · have := r.ev (star b * h * b) (by simp [star_mul, h1, mul_assoc]) (uu h h2) ((ρ b)⁻¹ * x)
    simp only [← map_inv, dm, dr, map_mul, star_inv] at this ⊢
    simp only [map_inv] at this ⊢
    convert this using 2 <;> group

end
end UnitaryTraceComparison.G1
end
section

open MeasureTheory Set Function
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.G1
section
variable {Γ H : Type} [Group Γ] [StarMul Γ] [Group H] {ρ : Γ →* H} {dg : H → H} {φ : H → ℂ} {Ψ : H → H → ℂ}
  [Countable Γ] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure H} [μ.IsMulLeftInvariant] {z : H} {D : Set H}

theorem disj {Λ : Subgroup H} (hD : IsFundamentalDomain Λ D μ) {a b : H} (ha : a ∈ Λ) (hb : b ∈ Λ) (h : a ≠ b) :
    AEDisjoint μ ((fun x => a * x) '' D) ((fun x => b * x) '' D) :=
  hD.aedisjoint (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) fun e => h (congrArg Subtype.val e)

end
end UnitaryTraceComparison.G1
end
