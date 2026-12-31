import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (X : Mx (cy p K Ω) g n P E)
theorem eventually_conjugator_mem_layer (sh : ShrinkingClaim) (z : Multiplicative ℤ_[p] →ₜ* P) (O : OpenSubgroup P)
    (h : ∀ᶠ e in 𝓝 1, ∃ q, e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (q * z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) * q⁻¹)) :
    ∀ᶠ e in 𝓝 1, ∃ q ∈ O, e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (q * z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) * q⁻¹) := by
  have cc : Continuous (cy p K Ω) := cyclotomicCharacter.continuous p K Ω
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have sc : ∀ (x : E) (u : ℤ_[p]), x * X.j (z (ofAdd 1)) * x⁻¹ = X.j (z (ofAdd u)) → ∀ t, x * X.j (z (ofAdd t)) * x⁻¹ = X.j (z (ofAdd (u * t))) :=
    fun x u => conj_ofAdd_eq_ofAdd_mul_of_one (X.j.comp z) (X.j.comp z) x u
  have kq : ∀ q, X.π (X.j q) = 1 := fun q => (X.ex _).2 ⟨q, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Subgroup E, ∀ e, e ∈ N ↔ e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (z (ofAdd (cy p K Ω (X.π e) : ℤ_[p]))) :=
    ⟨{ carrier := {e | e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])))}
       mul_mem' := fun {x y} hx hy => by
        show x * y * X.j (z (ofAdd 1)) * (x * y)⁻¹ = _
        calc _ = x * (y * X.j (z (ofAdd 1)) * y⁻¹) * x⁻¹ := by group
          _ = _ := by rw [show y * X.j (z (ofAdd 1)) * y⁻¹ = _ from hy, sc x _ hx, map_mul X.π, map_mul (cy p K Ω), Units.val_mul]
       one_mem' := by simp
       inv_mem' := fun {x} hx => by
        have := sc x _ hx ((cy p K Ω (X.π x))⁻¹ : ℤ_[p]ˣ)
        rw [Units.mul_inv] at this
        show x⁻¹ * X.j (z (ofAdd 1)) * x⁻¹⁻¹ = _
        rw [map_inv, map_inv, ← this]
        group }, fun _ => Iff.rfl⟩
  have cN : IsClosed (N : Set E) := by
    rw [show (N : Set E) = {e | e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])))} from Set.ext hN]
    exact isClosed_eq ((continuous_id.mul continuous_const).mul continuous_inv)
      (X.j.continuous.comp (z.continuous.comp (continuous_ofAdd.comp (Units.continuous_val.comp (cc.comp X.π.continuous)))))
  have cA : IsClosed (X.π.toMonoidHom.ker : Set E) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage X.π.continuous
  obtain ⟨W, oW, eW⟩ := (X.j.continuous.isClosedEmbedding X.inj).isInducing.isOpen_iff.1 O.isOpen
  have mW : ∀ x, X.j x ∈ W ↔ x ∈ O := fun x => Set.ext_iff.1 eW x
  have := sh E N X.π.toMonoidHom.ker W cN cA inferInstance (oW.mem_nhds (by rw [← map_one X.j]; exact (mW 1).2 (one_mem O))) (mem_of_superset h fun e ⟨q, k⟩ =>
    Set.mem_mul.2 ⟨X.j q, kq q, (X.j q)⁻¹ * e, (hN _).2 (by
      rw [map_mul, map_inv, kq, inv_one, one_mul]
      calc _ = (X.j q)⁻¹ * (e * X.j (z (ofAdd 1)) * e⁻¹) * X.j q := by group
        _ = _ := by rw [k]; simp only [map_mul, map_inv]; group), by group⟩)
  refine mem_of_superset this ?_
  rintro _ ⟨x, ⟨ax, wx⟩, y, ⟨ny, -⟩, rfl⟩
  obtain ⟨q, rfl⟩ := (X.ex x).1 ax
  refine ⟨q, (mW q).1 wx, ?_⟩
  show X.j q * y * X.j (z (ofAdd 1)) * (X.j q * y)⁻¹ = _
  rw [map_mul X.π, kq, one_mul]
  calc _ = X.j q * (y * X.j (z (ofAdd 1)) * y⁻¹) * (X.j q)⁻¹ := by group
    _ = _ := by rw [(hN y).1 ny]; simp only [map_mul, map_inv]
end
end ProPGrothendieck.MotivicMarkedExtensions
