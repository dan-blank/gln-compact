import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.MetabelianJets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CycleJets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing

namespace AbsoluteGrothendieck.UniformWeights.Jet
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem T_chi (τ σ : padicInertiaSubgroup p) (k : ℤ) : inertiaRingHom p τ (cyclotomicCharPow p σ k) = cyclotomicCharPow p σ k :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) τ _

def leafJetFunctionals {V : Type} [Group V] [TopologicalSpace V] {m : ℕ} (φ : Fin m → V → ℂ_[p]) (j : ℕ) :
    Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {f | IsLeafJetFunctional p φ j f}
  add_mem' := by
    rintro f g ⟨f1, f2, f4⟩ ⟨g1, g2, g4⟩
    refine ⟨f1.add g1, fun y => ?_, fun l h2 y => ?_⟩
    · convert (PolynomialFunctionAlgebra p φ).add_mem (f2 y) (g2 y) using 1
      funext v
      simp only [Pi.add_apply]
      ring
    · have := dif_fun_add₂ l (fun z => f (z * y) - f z) fun z => g (z * y) - g z
      rw [f4 l h2 y, g4 l h2 y, add_zero] at this
      rw [← this]
      congr 1
      funext z
      simp only [Pi.add_apply]
      ring
  zero_mem' := ⟨continuous_const, fun _ => by simp only [Pi.zero_apply, sub_self]; exact (PolynomialFunctionAlgebra p φ).zero_mem,
    fun l _ _ => by simpa using dif_fun_zero₂ l⟩
  smul_mem' := by
    rintro c f ⟨f1, f2, f4⟩
    refine ⟨continuous_const.mul f1, fun y => ?_, fun l h2 y => ?_⟩
    · convert (PolynomialFunctionAlgebra p φ).smul_mem (f2 y) c using 1
      funext v
      simp [mul_sub]
    · have := dif_map_addMonoidHom (AddMonoidHom.mulLeft c) l fun z => f (z * y) - f z
      rw [f4 l h2 y, map_zero] at this
      rw [← this]
      congr 1
      funext z
      simp [mul_sub]

theorem map_comp_mem_polynomialFunctionAlgebra {V W : Type} {m : ℕ} (φ : Fin m → V → ℂ_[p]) (ψ : Fin m → W → ℂ_[p]) (i : W → V)
    (T : ℂ_[p] →+* ℂ_[p]) (h : ∀ k, ∃ c : ℂ_[p], ∀ w, T (φ k (i w)) = c * ψ k w) (g : V → ℂ_[p])
    (hg : g ∈ PolynomialFunctionAlgebra p φ) : (fun w => T (g (i w))) ∈ PolynomialFunctionAlgebra p ψ := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨c, hc⟩ := h k
    have : (fun w => T (φ k (i w))) = c • ψ k := funext hc
    rw [this]
    exact (PolynomialFunctionAlgebra p ψ).smul_mem (Algebra.subset_adjoin ⟨k, rfl⟩) c
  | algebraMap r => exact (PolynomialFunctionAlgebra p ψ).algebraMap_mem (T r)
  | add x y _ _ hx hy => simp only [Pi.add_apply, map_add]; exact (PolynomialFunctionAlgebra p ψ).add_mem hx hy
  | mul x y _ _ hx hy => simp only [Pi.mul_apply, map_mul]; exact (PolynomialFunctionAlgebra p ψ).mul_mem hx hy

theorem isLeafJetFunctional_comp {V W : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] {m : ℕ}
    (φ : Fin m → V → ℂ_[p]) (ψ : Fin m → W → ℂ_[p]) (i : W →* V) (hi : Continuous i) (T : ℂ_[p] →+* ℂ_[p])
    (hT : Continuous T) (h : ∀ k, ∃ c : ℂ_[p], ∀ w, T (φ k (i w)) = c * ψ k w) (j : ℕ) (f : V → ℂ_[p])
    (hf : IsLeafJetFunctional p φ j f) : IsLeafJetFunctional p ψ j fun w => T (f (i w)) := by
  refine ⟨hT.comp (hf.1.comp hi), fun y => ?_, fun l h2 y => ?_⟩
  · simpa only [map_sub, map_mul] using map_comp_mem_polynomialFunctionAlgebra p φ ψ i T h _ (hf.2.1 (i y))
  · have e1 := dif_map_addMonoidHom T.toAddMonoidHom l fun z => f (i z * i y) - f (i z)
    rw [dif_comp_monoidHom₂ i l fun z => f (z * i y) - f z, hf.2.2 _ (by simpa using h2), map_zero] at e1
    rw [← e1]
    congr 1
    funext z
    simp

theorem cycleJetCondition_passesToOpenSubgroups : PassesToOpenSubgroups₂ p (c1 p) := by
  intro H0 F _ _ _ _ _ _ ρ V H1 h ρ1 hV hH1 hA he hJ U hU m φ w hl hφ j
  let up : U →* U.map V.subtype := V.subtype.subgroupMap U
  let dn : U.map V.subtype →* U := MonoidHom.mk' (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.ofMapSubtype U) fun _ _ => rfl
  have hup : Continuous up := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hdn : Continuous dn := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hsur : Function.Surjective dn := fun u => ⟨up u, rfl⟩
  obtain ⟨H, hH, hH0, hK, hsp⟩ := hJ (U.map V.subtype) (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isOpen_map_subtype_of_isOpen₂ hV U hU) m (fun i u => φ i (dn u)) w
    (hl.map' (LinearMap.funLeft ℂ_[p] ℂ_[p] dn)
      (LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective _ _ _ hsur)))
    (fun i => ⟨(hφ i).1, by
      obtain ⟨H, h1, h2, h3⟩ := (hφ i).2
      exact ⟨H, h1, h2.trans h, GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.eig_dn p (ρ := ρ) (h10 := h) ρ1 he h2 h3⟩⟩) j
  have hK1 : actionPreservesSubgroup p ρ1 (H ⊓ H1) U := fun σ hσ u => by
    rw [← Subgroup.mem_map_iff_mem V.subtype_injective, ← Subgroup.mem_map_iff_mem V.subtype_injective (x := u)]
    rw [Subgroup.coe_subtype, he]
    exact hK ⟨σ, h σ.2⟩ hσ.1 u
  refine ⟨H ⊓ H1, by rw [Subgroup.coe_inf]; exact hH.inter hH1, inf_le_right, hK1, fun f hf => ?_⟩
  have h1 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] up)
    (hsp _ (isLeafJetFunctional_comp p φ _ dn hdn (RingHom.id _) continuous_id (fun k => ⟨1, fun _ => (one_mul _).symm⟩) j f hf))
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨g, ⟨hg, k, hk⟩, rfl⟩
  refine ⟨isLeafJetFunctional_comp p _ φ up hup (RingHom.id _) continuous_id (fun k => ⟨1, fun _ => (one_mul _).symm⟩) j g hg,
    k, fun σ hσ => ?_⟩
  refine (congrArg (· ∈ PolynomialFunctionAlgebra p φ) (funext fun v => ?_)).mp (map_comp_mem_polynomialFunctionAlgebra p _ φ up (RingHom.id _)
    (fun k => ⟨1, fun _ => (one_mul _).symm⟩) _ (hk ⟨σ, h σ.2⟩ hσ.1))
  have e : (⟨ρ ⟨σ, h σ.2⟩ (up v), (hK ⟨σ, h σ.2⟩ hσ.1 _).2 (up v).2⟩ : U.map V.subtype) =
      up ⟨ρ1 σ v, (hK1 σ hσ v).2 v.2⟩ := Subtype.ext (he σ v).symm
  exact congrArg (fun z => inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (g z) - cyclotomicCharPow p σ k * g (up v)) e

end
end AbsoluteGrothendieck.UniformWeights.Jet
