import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
section
variable {V U A R : Type} [Group V] [Group U] [CommRing R]
def commutatorValues (R : Type) [CommRing R] (j : U →* V) : (V → R) →ₗ[R] U × U → R := LinearMap.funLeft R R fun q => j (q.1 * q.2 * q.1⁻¹ * q.2⁻¹)
def g3c (χ : V →* R) (f : V → R) : Prop := ∀ u v, f (u * v) = f u + χ u * f v
theorem twisted_cocycle_conj {χ : V →* R} {f : V → R} (h : g3c χ f) (a b : V) : f (a * b * a⁻¹) = χ a * f b - (χ b - 1) * f a := by
  have k : χ a * χ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [h _ _, twistedCocycle_inv h, map_mul]
  linear_combination (-(χ b * f a)) * k
variable [TopologicalSpace V] [CommRing A] [TopologicalSpace A]
def cocycleImageSpan (ι : A →+* R) (ψ : V →* A) : Submodule R (V → R) := Submodule.span R ((ι ∘ ·) '' ContinuousTwistedCocycles ψ)
end
section
variable {p h : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  {A R : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [CommRing R]
variable (u : IsUniversalSurfaceCharacter x χ) (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α) (f2 : ∀ w, mu X w = 0 → ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w)
include f2 in
theorem exists_mem_cocycleImageSpan_comp_eq₂ {e : SurfacePowerSeriesRing p h →+* R} {i} (n : IsUnit (e (X i))) (w) (hw : mu (e ∘ X) w = 0) : ∃ f ∈ cocycleImageSpan e χ, f ∘ x = w := by
  classical
  let η : _ → SurfacePowerSeriesRing p h := fun l => kaPhi X (Pi.single l 1)
  obtain ⟨s, hs⟩ : IsUnit (e (η i.swap)) := by
    cases i <;> simpa [η, koszulMap_eq_mu, mu, Pi.single_apply] using n
  choose c m v using fun l => f2 (η i.swap • Pi.single l 1 - η l • Pi.single i.swap 1) (by rw [← koszulMap_eq_mu, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  have z : ∑ l, w l * e (η l) = 0 := by
    rw [← hw, ← koszulMap_eq_mu, pi_eq_sum_univ' w, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, koszulMap_eq_mu, ← pi_eq_sum_univ' w, smul_eq_mul, show η l = _ from koszulMap_eq_mu _ _, ← symplecticForm_comp_ringHom]
    exact congrArg (w l * mu (e ∘ X) ·) (funext fun j => by simp [Pi.single_apply, apply_ite e])
  refine ⟨s⁻¹.1 • ∑ l, w l • e ∘ c l, Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, m l, rfl⟩)), funext fun j => ?_⟩
  have : ∀ l, e (c l (x j)) = (if j = l then s.1 else 0) - e (η l) * if j = i.swap then 1 else 0 := fun l => by
    rw [show c l (x j) = _ from congrFun (v l) j]; simp [Pi.single_apply, apply_ite e, hs]
  simp only [Function.comp, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, this, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, z]
  simp [mul_left_comm, -Fintype.sum_sum_type]
include u f1 f2
end
end ProPGrothendieck.IR
