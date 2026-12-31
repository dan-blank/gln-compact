import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Scalars.ScalarModuloLine
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.InnerGroupReducible
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
theorem exists_orthogonal_minor_eq_sq {R : Type} [CommRing R] {h : ℕ} (h2 : 2 ≤ h) (ξ : Fin h ⊕ Fin h → R) (i) : ∃ w b, mu ξ w = 0 ∧ ξ i * w b - ξ b * w i = ξ i ^ 2 := by
  have := Fin.nontrivial_iff_two_le.2 h2
  rcases i with a | a <;> obtain ⟨b, n⟩ := exists_ne a
  · exact ⟨Pi.single (.inl b) (ξ (.inl a)) + Pi.single (.inr a) (ξ (.inr b)), .inl b, by simp [mu, Pi.single_apply, mul_comm], by simp [n.symm, sq]⟩
  · exact ⟨Pi.single (.inr b) (ξ (.inr a)) + Pi.single (.inl a) (ξ (.inl b)), .inr b, by simp [mu, Pi.single_apply, mul_comm], by simp [n.symm, sq]⟩
theorem scalar_integral_and_specializes {S K : Type} [CommRing S] [IsDomain S] [Field K] {h : ℕ} (h2 : 2 ≤ h) {φ : MvPowerSeries (Fin h ⊕ Fin h) S →+* K} (fi : Function.Injective φ) (s : K) (J : Matrix _ _ _)
    (H : ∀ w, mu X w = 0 → ∃ m, ∀ k, m * φ (X k) = φ ((J *ᵥ w) k) - s * φ (w k)) : ∃ t, s = φ t ∧ ∀ (R : Type) [CommRing R] (ev : _ →+* R) w, mu (ev ∘ X) w = 0 →
      ∀ a b, ev (X a) * ((J.map ev *ᵥ w) b - ev t * w b) = ev (X b) * ((J.map ev *ᵥ w) a - ev t * w a) := by
  classical
  let o : Fin h := ⟨0, by omega⟩
  have e : ∀ i, ∃ P, φ P = s * φ (X i ^ 2) := fun i => by
    obtain ⟨w, b, m, e⟩ := exists_orthogonal_minor_eq_sq h2 (X (R := S)) i
    obtain ⟨n, k⟩ := H w m
    refine ⟨X i * (J *ᵥ w) b - X b * (J *ᵥ w) i, ?_⟩
    simp only [← e, map_sub, map_mul]
    linear_combination φ (X b) * k i - φ (X i) * k b
  obtain ⟨P, e1⟩ := e (.inl o)
  obtain ⟨P', e2⟩ := e (.inr o)
  obtain ⟨t, rfl⟩ : X (.inl o) ^ 2 ∣ P := X_pow_dvd_iff.2 fun d n => by
    have := X_pow_dvd_iff.1 (show X (.inl o) ^ 2 ∣ P * X (.inr o) ^ 2 from ⟨P', fi (by rw [map_mul, map_mul, e1, e2]; ring)⟩) (d + .single (.inr o) 2) (by simpa using n)
    rwa [X_pow_eq, coeff_add_mul_monomial, mul_one] at this
  obtain rfl : s = φ t := by
    rw [map_mul, mul_comm] at e1
    exact (mul_right_cancel₀ ((map_ne_zero_iff _ fi).2 (pow_ne_zero _ fun z => by simpa using congrArg (coeff (.single (.inl o) 1)) z)) e1).symm
  refine ⟨t, rfl, fun R _ ev w m a b => ?_⟩
  obtain ⟨n, k⟩ := exists_eq_smul_symplecticRow o (fun j => X a * (J b j - t * Pi.single (M := fun _ => _) b 1 j) - X b * (J a j - t * Pi.single (M := fun _ => _) a 1 j)) fun v z => fi (by
    obtain ⟨n, k⟩ := H v z
    simp only [dotProduct, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.single_apply, boole_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_sub, map_mul, map_zero]
    simp only [mulVec, dotProduct] at k
    rw [← k, ← k]; ring)
  have : ∀ j, ev (X a) * (ev (J b j) - ev t * if j = b then 1 else 0) - ev (X b) * (ev (J a j) - ev t * if j = a then 1 else 0) = ev n * symplecticRow (ev ∘ X) j := fun j => by
    have := congrArg ev (congrFun k j)
    simp only [Pi.single_apply, map_sub, map_mul, apply_ite ev, map_one, map_zero] at this
    rw [this]
    cases j <;> simp [symplecticRow]
  have z : ∑ j, ev n * symplecticRow (ev ∘ X) j * w j = 0 := by simp only [mul_assoc, ← Finset.mul_sum]; rw [mu_eq_symplecticRow_dotProduct, dotProduct] at m; rw [m, mul_zero]
  simpa only [← this, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, boole_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_eq_zero, mulVec, dotProduct, map_apply] using z
end ProPGrothendieck.IR
