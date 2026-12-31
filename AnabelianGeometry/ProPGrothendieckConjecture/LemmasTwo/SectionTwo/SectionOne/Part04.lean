import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
variable {p : ℕ} [Fact p.Prime] {g n k : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E]
  {X : CuspidalExtension.Mx (cy p K Ω) g n P E} {ι : Ω →+* PadicAlgCl p}
omit [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] in
theorem mem_procyclic_closure_conj_padicLine_iff (x : Multiplicative ℤ_[p] →ₜ* P) (q y : P) : y ∈ Cyc (q * x (ofAdd 1) * q⁻¹) ↔ ∃ t, q * x t * q⁻¹ = y := by
  have c : Continuous fun t => q * x t * q⁻¹ := by fun_prop
  refine ⟨fun o => Subgroup.topologicalClosure_minimal _ (t := ((MulAut.conj q).toMonoidHom.comp x.toMonoidHom).range) (Subgroup.zpowers_le.2 ⟨_, rfl⟩) (isCompact_range c).isClosed o, ?_⟩
  rintro ⟨t, rfl⟩
  refine PadicInt.denseRange_natCast.induction_on (p := fun t => q * x (ofAdd t) * q⁻¹ ∈ Cyc (q * x (ofAdd 1) * q⁻¹)) t.toAdd ((Subgroup.isClosed_topologicalClosure _).preimage c) fun n => subset_closure ⟨n, ?_⟩
  simp only [zpow_natCast, conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one]
omit [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] in
theorem exists_maxCyc_root (S : CuspidalExtension.ProPSurfaceGroup p g n P) (l : 2 < 2 * g + n) {y : P} (o : y ≠ 1) : ∃ z, MaxCyc z ∧ y ∈ Cyc z ∧ ∀ (c : MulAut P) q, c y ∈ Cyc (q * y * q⁻¹) → c z ∈ Cyc (q * z * q⁻¹) := by
  obtain ⟨x, x1, x2, x3⟩ := finiteOrderExponent_CZ_holds p g n P S y l o
  have m : ∀ a, a ∈ Cyc (x (ofAdd 1)) ↔ Commute a y := fun a => by simpa [x2, eq_comm] using mem_procyclic_closure_conj_padicLine_iff x 1 a
  have cm : ∀ a : P, ∀ b ∈ Cyc a, Commute a b := fun a b o => Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.topologicalClosure_minimal _ (t := Subgroup.centralizer {a})
    (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 rfl)) (Set.isClosed_centralizer _) o) |>.symm
  refine ⟨x (ofAdd 1), ⟨fun e => one_ne_zero (α := ℤ_[p]) (x1 (e.trans (map_one x).symm)), fun a h => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ((m a).2 (cm a y (h ((m y).2 rfl))))) (Subgroup.isClosed_topologicalClosure _)⟩,
    (m y).2 rfl, fun c q h => ?_⟩
  obtain ⟨s, e⟩ := (x2 (q⁻¹ * c y * q)).1 (by simpa [mul_assoc] using ((cm _ _ h).symm.conj q⁻¹))
  obtain ⟨t, f⟩ := x3 (q⁻¹ * c (x (ofAdd 1)) * q) s s (by rintro rfl; exact o (by simpa [mul_assoc, inv_mul_eq_one] using e)) (by
    rw [← e, mul_inv_eq_iff_eq_mul]; simpa [mul_assoc] using ((((x2 _).2 ⟨ofAdd 1, rfl⟩).map c).conj q⁻¹).eq)
  exact (mem_procyclic_closure_conj_padicLine_iff x q _).2 ⟨t, by rw [← f]; simp [mul_assoc]⟩
variable {κ₀ : E →* MulAut P} (hκ : ∀ e q, X.j (κ₀ e q) = e * X.j q * e⁻¹)
include hκ
omit hκ
end ProPGrothendieck.MotivicMarkedExtensions.G
