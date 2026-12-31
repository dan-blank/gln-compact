import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowersGenerate
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.FrobeniusData
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.E
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification.B Module Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G]
theorem dense_closure_ofAdd_one_padicInt : Dense (Subgroup.closure {ofAdd (1 : ℤ_[p])} : Set (Multiplicative ℤ_[p])) := by
  refine Dense.mono (s₁ := Set.range fun n : ℕ => ofAdd (n : ℤ_[p])) ?_ (PadicInt.denseRange_natCast (p := p))
  rintro _ ⟨n, rfl⟩
  have : ofAdd (n : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ n := by rw [← ofAdd_nsmul]; simp
  have h2 := (Subgroup.closure {ofAdd (1 : ℤ_[p])}).pow_mem (Subgroup.subset_closure (Set.mem_singleton _)) n
  rwa [← this] at h2
theorem exists_continuous_padic_power_hom (x : G) (hx : ∀ V : OpenNormalSubgroup G, ∃ k, x ^ p ^ k ∈ V) : ∃ f : Multiplicative ℤ_[p] →ₜ* G, f (ofAdd 1) = x := by
  have H (V : OpenNormalSubgroup G) : ∃ t : Multiplicative ℤ_[p] →* G ⧸ V.toSubgroup, IsLocallyConstant t ∧ t (ofAdd 1) = QuotientGroup.mk' V.toSubgroup x := by
    have : DiscreteTopology (G ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
    obtain ⟨k, hk⟩ := hx V
    obtain ⟨c, hc⟩ := exists_padicHom_apply_one_of_pow_prime_pow_eq_one (p := p) (QuotientGroup.mk' V.toSubgroup x) k ((map_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 hk))
    exact ⟨c.toMonoidHom, (IsLocallyConstant.iff_continuous _).2 c.continuous_toFun, hc⟩
  choose t h0 h1 using H
  obtain ⟨f, hf⟩ := CuspidalExtension.exists_lift_of_maps_to_finite_quotients dense_closure_ofAdd_one_padicInt t h0 (by rintro _ rfl; exact ⟨x, h1⟩)
  exact ⟨f, CuspidalExtension.eq_of_forall_openNormal_quotient_eq fun V => by rw [hf, h1]⟩
end
end ProPGrothendieck.RestrictedRamification.E
