import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.SmallDiscValues
import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.FrameCocycle
import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.ChowMembership

open Matrix Filter Complex
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw C
namespace W
variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] [Fact l.Prime] {Φ : Raw K₀ n g} {Z : Lin n g} {c} {z : Fin n → ℂ}
  (h : LG.Std Φ K₀ l)
include h

theorem admissible_of_mem_level_ring {io : ℂ →+* ℂ_[p]} (hz : G0 Φ io z) {ν} {G : Fn n} (hG : (fun τ : Φ.T => G τ) ∈ LG.LevelRing Φ K₀ (l ^ ν)) : G ∈ Φ.SlowGrowthSubring io z := by
  obtain ⟨X, e⟩ := tow_gen h ν
  rw [← e] at hG
  refine mem_admissible_iff.2 ⟨h.fam.mem_analyticSubring_of_analyticAt hz.1 ((X.an _ hG z hz.1).congr (extendZero_eventuallyEq_of_eq h.fam.dom.1 (fun _ => rfl) hz.1)), polynomialGrowth_of_mem_integralSeries fun d => ?_⟩
  have := X.tay_int ((io.comp (Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hz.1⟩)).comp X.S.subtype) h (fun f => hz.int h (X.int _ f.2)) ⟨_, hG⟩ d
  change ‖io (((∏ i, (d i).factorial : ℕ) : ℂ) * _) / _‖ ≤ 1 at this
  rwa [map_mul, map_natCast, mul_div_cancel_left₀ _ (multiFactorial_ne_zero d), ser_res h.fam G hz.1] at this

theorem alg_of (hz : z ∈ Φ.T) (hy : ∀ i, Φ.y z i ∈ Qb) : Alg Φ z := by
  have := h.fin
  obtain ⟨A, -, -, mo, -, e⟩ := h.fam.etale
  have i1 : ∀ u ∈ K₀, u ∈ Qb := fun u hu => mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨u, hu⟩ : K₀)).map K₀.val)
  have i2 : IsIntegral Qb (Φ.a z) := ⟨A.map ((MvPolynomial.aeval (Φ.y z)).toRingHom.codRestrict Qb
    (LevelRing.Z.aeval_mem Qb (fun r => i1 _ (mem_field_of_mem_localizedIntegers₂ r.2)) hy)), mo.map _, by rw [Polynomial.eval₂_map]; exact e z hz⟩
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (insert (Φ.a z) (Set.range (Φ.y z)))) := by
    have : Finite (insert (Φ.a z) (Set.range (Φ.y z)) : Set ℂ) := (Set.finite_range _).insert _
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact isIntegral_trans (A := Qb) _ i2
    · exact mem_algebraicClosure_iff'.1 (hy i)
  exact ⟨hz, IntermediateField.finiteDimensional_sup _ _⟩

theorem point (hS : Std Φ Z c) (io : ℂ ≃+* ℂ_[p]) (hz : G0 Φ io.toRingHom z) {x} (hx : Φ.Near io.toRingHom z x) :
    ∃ s, MemDiscOf Φ K₀ io.toRingHom s z ∧ x = io.toRingHom ∘ Φ.y s := by
  obtain ⟨ψ, a⟩ := exists_evalHom_regular h hz hx
  obtain ⟨s, e⟩ := hS.full (io.symm.toRingHom.comp ψ) fun f c _ k => io.symm_apply_eq.2 (by
    rw [(a f).1, k]; exact val_cst h.fam _ hz.1 x c)
  have e : ∀ f, ψ f = io.toRingHom (f.1 s) := fun f => io.symm_apply_eq.1 (e f)
  exact ⟨s, ⟨s.2, fun G k => e ⟨_, k⟩ ▸ (a ⟨_, k⟩).2.1⟩,
    funext fun i => (value_extendZero_coordinate h.fam _ hz.1 x i).symm.trans ((a ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩).1.symm.trans (e _))⟩

theorem back (io : ℂ ≃+* ℂ_[p]) {s} (hs : G0 Φ io.toRingHom s) {γ : Mx g ℤ_[l]} (t : Tr Φ io.toRingHom z s γ) :
    (∀ G : Fn n, (fun τ : Φ.T => G τ) ∈ RegK Φ K₀ → io.symm (Φ.val io.toRingHom z (io.toRingHom ∘ Φ.y s) G) = G s) ∧
    Φ.Sends (fun G => io.symm (Φ.val io.toRingHom z (io.toRingHom ∘ Φ.y s) G)) (· s) γ := by
  refine ⟨fun G k => io.symm_apply_eq.2 ?_, fun a m m' k => ?_⟩
  · rw [same_val h hs (cl_of_tr h hs t) near_self G k, val_self h hs.1]; rfl
  · obtain ⟨c, e⟩ := t.2.2.2 a m m' k
    exact ⟨io.symm c, fun i => io.symm_apply_eq.2 ((e i).trans (by simp))⟩

end W
end MumfordTateTateForms.LG.LevelRing
