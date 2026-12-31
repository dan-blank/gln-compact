import Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.PrismHomotopy
import Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.CupProductLeibniz
import Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.GeometricDatumPullback
import Reciprocity.RegularWeight.Algebra.CommutativeRings.CoherentRings
import Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.FiniteKernels
import Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.ZMod
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ShapiroCoefficientMap
section grp
variable {𝒢 : Type} [Group 𝒢] (e : 𝒢 →* 𝒢)
def partAwayFromIdempotent (g : 𝒢) : 𝒢 := (e g)⁻¹ * g
variable {e}
variable (hi : ∀ g, e (e g) = e g) (hc : ∀ g h, e h = 1 → e g * h = h * e g)
include hi in
theorem map_partAwayFromIdempotent (g : 𝒢) : e (partAwayFromIdempotent e g) = 1 := by simp [partAwayFromIdempotent, hi]
include hi hc in
theorem partAwayFromIdempotent_mul₂ (g h : 𝒢) : partAwayFromIdempotent e (g * h) = partAwayFromIdempotent e g * partAwayFromIdempotent e h := by
  have h1 := hc h⁻¹ _ (map_partAwayFromIdempotent hi g)
  rw [map_inv] at h1
  unfold partAwayFromIdempotent at h1 ⊢
  calc (e (g * h))⁻¹ * (g * h) = (e h)⁻¹ * ((e g)⁻¹ * g) * h := by simp [map_mul, mul_assoc]
    _ = ((e g)⁻¹ * g) * (e h)⁻¹ * h := by rw [h1]
    _ = _ := by simp [mul_assoc]
include hi hc in
theorem partAwayFromIdempotent_mul_map (g : 𝒢) : partAwayFromIdempotent e g * e g = g := by
  rw [← hc g _ (map_partAwayFromIdempotent hi g)]; simp [partAwayFromIdempotent]
theorem partAwayFromIdempotent_of_map_eq_one {h : 𝒢} (h1 : e h = 1) : partAwayFromIdempotent e h = h := by simp [partAwayFromIdempotent, h1]
end grp
theorem transl_sum {Λ 𝒢 N : Type} [CommRing Λ] [Group 𝒢] [AddCommGroup N] [Module Λ N] (x : MonoidAlgebra Λ 𝒢)
    (F : 𝒢 → N) (g : 𝒢) : transl N x F g = ∑ h ∈ x.coeff.support, x.coeff h • F (g * h) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  simp [Finsupp.sum, map_sum, ArithmeticGroupCohomology.transl_single]
section fn
variable {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] {ι : Γ →* 𝒢} {L L' : Level Λ 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢} {a : L.Act T} {a' : L'.Act T}
  {ρ : Representation Λ Γ N} {ρ' : Representation Λ Γ' N}
  (hS : SPartProjection ι L.K L'.K Γ' e)
  (hχ : ∀ k (h : k ∈ L'.K), L'.χ ⟨k, h⟩ = L.χ ⟨(e k)⁻¹ * k, (hS.memP k).1 h⟩)
def awayMap (f : Fn a N) : Fn a' N := ⟨fun g => f.val (partAwayFromIdempotent e g), fun k g => by
  show f.val (partAwayFromIdempotent e (g * k)) = (L'.χ ⟨k.1, k.2⟩).val • f.val (partAwayFromIdempotent e g)
  rw [partAwayFromIdempotent_mul₂ hS.idem hS.comm, hχ k.1 k.2]
  exact f.2 ⟨partAwayFromIdempotent e k, (hS.memP k).1 k.2⟩ _⟩
theorem awayMap_add (f f' : Fn a N) :
    awayMap (a' := a') hS hχ (f + f') = awayMap hS hχ f + awayMap hS hχ f' := ArithmeticGroupCohomology.Fn.ext fun _ => rfl
theorem awayMap_smul (t : T) (f : Fn a N) (hop : ∃ x : MonoidAlgebra Λ 𝒢, (∀ g ∈ x.coeff.support, e g = 1) ∧
    a.op t - x ∈ L.ideal ∧ a'.op t - x ∈ L'.ideal) : awayMap (a' := a') hS hχ (t • f) = t • awayMap hS hχ f := by
  obtain ⟨x, hx, h1, h2⟩ := hop
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  show transl N (a.op t) f.val (partAwayFromIdempotent e g) = transl N (a'.op t) (awayMap (a' := a') hS hχ f).val g
  refine (congrFun (ArithmeticGroupCohomology.Level.Act.congr N h1 f.2) _).trans ((?_ : _ = _).trans
    (congrFun (ArithmeticGroupCohomology.Level.Act.congr N h2 (awayMap (a' := a') hS hχ f).2) g).symm)
  rw [transl_sum, transl_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  show _ = _ • f.val (partAwayFromIdempotent e (g * h))
  rw [partAwayFromIdempotent_mul₂ hS.idem hS.comm, partAwayFromIdempotent_of_map_eq_one (hx h hh)]; rfl
variable (hρ : ∀ (γ : Γ') v (h : e (ι γ) ∈ L.K), ρ' γ v = ((L.χ ⟨e (ι γ), h⟩)⁻¹ : Λˣ) • ρ γ v)
include hρ in
theorem awayMap_rho (γ : Γ') (f : Fn a N) : awayMap (a' := a') hS hχ (coefficientRepresentation a ρ ι γ f) =
    coefficientRepresentation a' ρ' (ι.comp Γ'.subtype) γ (awayMap hS hχ f) := by
  have hk : e (ι γ) ∈ L.K := (hS.memG γ).1 γ.2
  have hk' : e (ι γ)⁻¹ ∈ L.K := by rw [map_inv]; exact inv_mem hk
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  show ρ γ (f.val ((ι γ)⁻¹ * partAwayFromIdempotent e g)) = ρ' γ (f.val (partAwayFromIdempotent e ((ι γ)⁻¹ * g)))
  rw [hρ γ _ hk, partAwayFromIdempotent_mul₂ hS.idem hS.comm, Units.smul_def, ← map_smul]
  congr 1
  have h2 : f.val ((ι γ)⁻¹ * partAwayFromIdempotent e g) = (L.χ ⟨e (ι γ)⁻¹, hk'⟩).val • f.val (partAwayFromIdempotent e (ι γ)⁻¹ * partAwayFromIdempotent e g) := by
    refine (congrArg f.val ?_).trans (f.2 ⟨e (ι γ)⁻¹, hk'⟩ _)
    show _ = partAwayFromIdempotent e (ι γ)⁻¹ * partAwayFromIdempotent e g * e (ι γ)⁻¹
    rw [mul_assoc, ← hS.comm _ _ (map_partAwayFromIdempotent hS.idem g), ← mul_assoc, partAwayFromIdempotent_mul_map hS.idem hS.comm]
  have h3 : (⟨e (ι γ)⁻¹, hk'⟩ : L.K) = ⟨e (ι γ), hk⟩⁻¹ := Subtype.ext (map_inv e _)
  rw [h2, h3, map_inv]
variable (hop : ∀ t, ∃ x : MonoidAlgebra Λ 𝒢, (∀ g ∈ x.coeff.support, e g = 1) ∧
    a.op t - x ∈ L.ideal ∧ a'.op t - x ∈ L'.ideal)
def phiMap : Fn a N →ₗ[T] Representation.coindV Γ'.subtype (coefficientRepresentation a' ρ' (ι.comp Γ'.subtype)) where
  toFun f := ⟨fun γ => awayMap hS hχ (coefficientRepresentation a ρ ι γ f), fun h γ => by
    show awayMap hS hχ (coefficientRepresentation a ρ ι (h.1 * γ) f) = _
    rw [map_mul, Module.End.mul_apply, awayMap_rho hS hχ hρ]⟩
  map_add' f f' := Subtype.ext (funext fun γ => show awayMap hS hχ (coefficientRepresentation a ρ ι γ (f + f')) =
    awayMap hS hχ (coefficientRepresentation a ρ ι γ f) + awayMap hS hχ (coefficientRepresentation a ρ ι γ f') by rw [map_add, awayMap_add])
  map_smul' t f := Subtype.ext (funext fun γ => show awayMap hS hχ (coefficientRepresentation a ρ ι γ (t • f)) =
    t • awayMap hS hχ (coefficientRepresentation a ρ ι γ f) by rw [map_smul, awayMap_smul hS hχ t _ (hop t)])
theorem phiMap_rho (δ : Γ) (f : Fn a N) : phiMap hS hχ hρ hop (coefficientRepresentation a ρ ι δ f) =
    Representation.coind Γ'.subtype (coefficientRepresentation a' ρ' (ι.comp Γ'.subtype)) δ (phiMap hS hχ hρ hop f) :=
  Subtype.ext (funext fun γ => show awayMap hS hχ (coefficientRepresentation a ρ ι γ (coefficientRepresentation a ρ ι δ f)) =
    awayMap hS hχ (coefficientRepresentation a ρ ι (γ * δ) f) by rw [map_mul]; rfl)
end fn
end IntegralDuality.ShapiroCoefficientMap
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ShapiroCoefficientIso
open IntegralDuality.ShapiroCoefficientMap
variable {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] {ι : Γ →* 𝒢} {L L' : Level Λ 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢} {a : L.Act T} {a' : L'.Act T}
  {ρ : Representation Λ Γ N} {ρ' : Representation Λ Γ' N}
  (hS : SPartProjection ι L.K L'.K Γ' e)
  (hχ : ∀ k (h : k ∈ L'.K), L'.χ ⟨k, h⟩ = L.χ ⟨(e k)⁻¹ * k, (hS.memP k).1 h⟩)
  (hρ : ∀ (γ : Γ') v (h : e (ι γ) ∈ L.K), ρ' γ v = ((L.χ ⟨e (ι γ), h⟩)⁻¹ : Λˣ) • ρ γ v)
  (hop : ∀ t, ∃ x : MonoidAlgebra Λ 𝒢, (∀ g ∈ x.coeff.support, e g = 1) ∧
    a.op t - x ∈ L.ideal ∧ a'.op t - x ∈ L'.ideal)
  (hW : ∀ g, ∃ γ, e (ι γ * g) ∈ L.K)
theorem rho_inj (γ : Γ) {v w : N} (h : ρ γ v = ρ γ w) : v = w := by
  have := congrArg (ρ γ⁻¹) h
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one] at this
include hW in
theorem phiMap_inj : Function.Injective (phiMap (a := a) (a' := a') (ρ := ρ) (ρ' := ρ') hS hχ hρ hop) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ArithmeticGroupCohomology.Fn.ext fun g => ?_
  obtain ⟨γ, hγ⟩ := hW g
  have h1 := congrArg (fun φ => (φ.1 γ).val (partAwayFromIdempotent e (ι γ * g))) hf
  change ρ γ (f.val ((ι γ)⁻¹ * partAwayFromIdempotent e (partAwayFromIdempotent e (ι γ * g)))) = 0 at h1
  rw [partAwayFromIdempotent_of_map_eq_one (map_partAwayFromIdempotent hS.idem _)] at h1
  have h2 : f.val ((ι γ)⁻¹ * partAwayFromIdempotent e (ι γ * g)) = 0 := rho_inj (ρ := ρ) γ (h1.trans (map_zero _).symm)
  have h3 : g = (ι γ)⁻¹ * partAwayFromIdempotent e (ι γ * g) * e (ι γ * g) := by rw [mul_assoc, partAwayFromIdempotent_mul_map hS.idem hS.comm]; simp
  show f.val g = 0
  rw [h3]
  exact (f.2 ⟨_, hγ⟩ _).trans (by show _ • f.val _ = 0; rw [h2, smul_zero])
def levelChangePreimageValue (ρ : Representation Λ Γ N) (ψ : Representation.coindV Γ'.subtype (coefficientRepresentation a' ρ' (ι.comp Γ'.subtype))) (g : 𝒢) (γ : Γ)
    (h : e (ι γ * g) ∈ L.K) : N := (L.χ ⟨_, h⟩).val • ρ γ⁻¹ ((ψ.1 γ).val (ι γ * g))
include hS hρ in
theorem levelChangePreimageValue_indep (ψ : Representation.coindV Γ'.subtype (coefficientRepresentation a' ρ' (ι.comp Γ'.subtype))) (g : 𝒢) (γ1 γ2 : Γ)
    (h1 : e (ι γ1 * g) ∈ L.K) (h2 : e (ι γ2 * g) ∈ L.K) : levelChangePreimageValue ρ ψ g γ2 h2 = levelChangePreimageValue ρ ψ g γ1 h1 := by
  have hd : e (ι (γ2 * γ1⁻¹)) ∈ L.K := by
    have : ι (γ2 * γ1⁻¹) = (ι γ2 * g) * (ι γ1 * g)⁻¹ := by simp [mul_assoc]
    rw [this, map_mul, map_inv]; exact mul_mem h2 (inv_mem h1)
  obtain ⟨δ, hδ⟩ : ∃ δ : Γ', (δ : Γ) = γ2 * γ1⁻¹ := ⟨⟨_, (hS.memG _).2 hd⟩, rfl⟩
  have hd' : e (ι δ) ∈ L.K := hδ ▸ hd
  have e1 : Γ'.subtype δ * γ1 = γ2 := by simp [hδ]
  have hψ := ψ.2 δ γ1
  rw [e1] at hψ
  have e2 : (ι δ)⁻¹ * (ι γ2 * g) = ι γ1 * g := by rw [hδ]; simp [mul_assoc]
  have hv : (ψ.1 γ2).val (ι γ2 * g) = ((L.χ ⟨_, hd'⟩)⁻¹ : Λˣ).val • ρ δ ((ψ.1 γ1).val (ι γ1 * g)) := by
    rw [hψ]
    show ρ' δ ((ψ.1 γ1).val ((ι δ)⁻¹ * (ι γ2 * g))) = _
    rw [e2, hρ δ _ hd', Units.smul_def]
  unfold levelChangePreimageValue
  rw [hv, map_smul, ← Module.End.mul_apply, ← map_mul, smul_smul]
  have e3 : γ2⁻¹ * (δ : Γ) = γ1⁻¹ := by rw [hδ]; group
  rw [e3]
  congr 1
  have hc : L.χ ⟨_, h2⟩ = L.χ ⟨_, hd'⟩ * L.χ ⟨_, h1⟩ := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    show e (ι γ2 * g) = e (ι δ) * e (ι γ1 * g)
    rw [← map_mul, hδ]; simp [mul_assoc]
  rw [hc, ← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul]
variable (ρ) in
def invFn (ψ : Representation.coindV Γ'.subtype (coefficientRepresentation a' ρ' (ι.comp Γ'.subtype))) : Fn a N :=
  ⟨fun g => levelChangePreimageValue ρ ψ g (hW g).choose (hW g).choose_spec, fun k g => by
    show levelChangePreimageValue ρ ψ (g * k) _ (hW (g * k)).choose_spec = (L.χ k).val • levelChangePreimageValue ρ ψ g _ (hW g).choose_spec
    obtain ⟨γ, h⟩ : ∃ γ, (hW g).choose = γ := ⟨_, rfl⟩
    have h0 := (hW g).choose_spec
    rw [h] at h0
    have h' : e (ι γ * (g * k)) ∈ L.K := by rw [← mul_assoc, map_mul]; exact mul_mem h0 (hS.eK _ k.2)
    rw [levelChangePreimageValue_indep hS hρ ψ (g * k) γ _ h', levelChangePreimageValue_indep hS hρ ψ g γ _ h0]
    have hk' : (k : 𝒢) ∈ L'.K := (hS.memP k).2 (mul_mem (inv_mem (hS.eK _ k.2)) k.2)
    have hv : (ψ.1 γ).val (ι γ * (g * k)) =
        (L.χ ⟨(e k)⁻¹ * k, (hS.memP k).1 hk'⟩).val • (ψ.1 γ).val (ι γ * g) := by
      rw [← mul_assoc, ← hχ k hk']; exact (ψ.1 γ).2 ⟨k, hk'⟩ _
    unfold levelChangePreimageValue
    rw [hv, map_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← map_mul, mul_comm (L.χ k),
      ← map_mul]
    congr 3
    apply Subtype.ext
    simp [map_mul, mul_assoc]⟩
include hW in
theorem phiMap_surj : Function.Surjective (phiMap (a := a) (a' := a') (ρ := ρ) (ρ' := ρ') hS hχ hρ hop) := by
  intro ψ
  refine ⟨invFn ρ hS hχ hρ hW ψ, Subtype.ext (funext fun δ => ArithmeticGroupCohomology.Fn.ext fun g => ?_)⟩
  have h0 : e (ι δ * ((ι δ)⁻¹ * partAwayFromIdempotent e g)) ∈ L.K := by
    rw [mul_inv_cancel_left, map_partAwayFromIdempotent hS.idem]; exact one_mem _
  show ρ δ (levelChangePreimageValue ρ ψ ((ι δ)⁻¹ * partAwayFromIdempotent e g) _ (hW _).choose_spec) = (ψ.1 δ).val g
  rw [levelChangePreimageValue_indep hS hρ ψ _ δ _ h0]
  unfold levelChangePreimageValue
  have h1 : (⟨_, h0⟩ : L.K) = 1 := Subtype.ext (by simp [map_partAwayFromIdempotent hS.idem])
  rw [h1, map_one, Units.val_one, one_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply, mul_inv_cancel_left]
  have hk : e g ∈ L'.K := (hS.memP _).2 (by rw [hS.idem, inv_mul_cancel]; exact one_mem _)
  have hχ1 : L'.χ ⟨e g, hk⟩ = 1 := by
    rw [hχ, ← map_one L.χ]; congr 1; exact Subtype.ext (by simp [hS.idem])
  have := (ψ.1 δ).2 ⟨e g, hk⟩ (partAwayFromIdempotent e g)
  rw [hχ1, Units.val_one, one_smul] at this
  refine this.symm.trans ?_
  show (ψ.1 δ).val (partAwayFromIdempotent e g * e g) = _
  rw [partAwayFromIdempotent_mul_map hS.idem hS.comm]
def repIso : coefficientModule a ρ ι ≅ Rep.coind Γ'.subtype (coefficientModule a' ρ' (ι.comp Γ'.subtype)) :=
  Rep.mkIso (Representation.IntertwiningMap.ofBijective
    { toLinearMap := phiMap hS hχ hρ hop, isIntertwining' := fun g => LinearMap.ext fun f => phiMap_rho hS hχ hρ hop g f }
    ⟨phiMap_inj hS hχ hρ hop hW, phiMap_surj hS hχ hρ hop hW⟩)
def cohIso (j : ℕ) : AutomorphicCohomology.coefficientCohomology a ρ ι j ≃ₗ[T] AutomorphicCohomology.coefficientCohomology a' ρ' (ι.comp Γ'.subtype) j :=
  ((groupCohomology.functor T Γ j).mapIso (repIso hS hχ hρ hop hW) ≪≫ groupCohomology.coindIso _ j).toLinearEquiv
end IntegralDuality.ShapiroCoefficientIso
end
end
section
namespace IntegralDuality
theorem shP : ShP := by
  intro Λ T Γ 𝒢 N _ _ _ _ _ _ _ ι L L' Γ' e a a' ρ ρ' hS hW hχ hρ hop j
  exact ⟨ShapiroCoefficientIso.cohIso hS hχ hρ hop hW j⟩
end IntegralDuality
end
section
noncomputable section
namespace IntegralDuality
theorem tripleLongExactSequence_holds : TripleLongExactSequence := tripleLongExactSequence_of_elem elem
theorem coefficientLongExactSequence_holds : CoefficientLongExactSequence := coefficientLongExactSequence_of_elem elem
theorem htp : ContiguousMapsAgree := contiguousMapsAgree_of_elem elem
theorem cmp : Cmp := cmp_of elem
theorem piH : PiH := piH_of elem
theorem relativeLongExactSequence_holds : RelativeLongExactSequence := relativeLongExactSequence_of_elem_cmp_mapLaw elem cmp mapLaw
theorem stratumRestrictionSurjective_holds : StratumRestrictionSurjective := stratumRestrictionSurjective_of_elem_htp_mapLaw elem htp mapLaw
theorem strataRestrictionInjective_holds : StrataRestrictionInjective := strataRestrictionInjective_of_elem_htp_mapLaw elem htp mapLaw
theorem intN3 : InteriorCupNaturality := intN3_of elem
theorem siegS : SiegelStratumInteriorClassExtends := siegS_of elem relativeLongExactSequence_holds stratumRestrictionSurjective_holds mapLaw cmp
theorem pullS : GeometricDatumSLevel := pullS_of geometricDatum_pullback_holds
theorem intN1 : InteriorMapNaturality := intN1_of elem semi
theorem intN2 : InteriorConnectingNaturality := intN2_of elem coefficientLongExactSequence_holds
theorem bdK : BdK := bdK_of elem tripleLongExactSequence_holds relativeLongExactSequence_holds strataRestrictionInjective_holds stratumRestrictionSurjective_holds cmp mapLaw
end IntegralDuality
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CochainMapFunctoriality
open CategoryTheory MonoidalCategory
open scoped Classical
variable {k Γ S : Type} [CommRing k] [Group Γ] [MulAction Γ S]
variable (k Γ S) in
abbrev permutationModuleRep : Rep.{0} k Γ := Rep.of (IntegralDuality.Top.finRho S (Representation.trivial k Γ k))
def te (N : Rep.{0} k Γ) : TensorProduct k N (S →₀ k) ≃ₗ[k] (S →₀ N) := TensorProduct.finsuppScalarRight k k N S
theorem tensorFinsuppEquiv_tmul_single (N : Rep.{0} k Γ) (n : N) (s : S) (c : k) : te N (n ⊗ₜ Finsupp.single s c) = Finsupp.single s (c • n) := by
  ext t
  simp only [te, TensorProduct.finsuppScalarRight_apply_tmul_apply, Finsupp.single_apply]
  split_ifs <;> simp
theorem te_equivariant (N : Rep.{0} k Γ) (g : Γ) :
    (te N).toLinearMap ∘ₗ (N.ρ.tprod (permutationModuleRep k Γ S).ρ) g = IntegralDuality.Top.finRho S N.ρ g ∘ₗ (te N).toLinearMap := by
  refine TensorProduct.ext' fun n y => ?_
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [TensorProduct.tmul_add, map_add, hu, hv, ← map_add, ← TensorProduct.tmul_add]
  | single s c =>
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [Representation.tprod_apply, TensorProduct.map_tmul]
    simp [IntegralDuality.Top.finRho, tensorFinsuppEquiv_tmul_single]
def tensorPermutationToFinsupp (N : Rep.{0} k Γ) : N ⊗ permutationModuleRep k Γ S ⟶ Rep.of (IntegralDuality.Top.finRho S N.ρ) := Rep.ofHom ⟨(te N).toLinearMap, te_equivariant N⟩
def finsuppToTensorPermutation (N : Rep.{0} k Γ) : Rep.of (IntegralDuality.Top.finRho S N.ρ) ⟶ N ⊗ permutationModuleRep k Γ S := Rep.ofHom ⟨(te N).symm.toLinearMap, fun g => by
  rw [LinearEquiv.toLinearMap_symm_comp_eq, ← LinearMap.comp_assoc, te_equivariant, LinearMap.comp_assoc,
    LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.comp_id]⟩
theorem tensorPermutationToFinsupp_comp_inv (N : Rep.{0} k Γ) : tensorPermutationToFinsupp (S := S) N ≫ finsuppToTensorPermutation N = 𝟙 _ := by
  ext x; simp [tensorPermutationToFinsupp, finsuppToTensorPermutation]
theorem finsuppToTensorPermutation_comp_inv (N : Rep.{0} k Γ) : finsuppToTensorPermutation (S := S) N ≫ tensorPermutationToFinsupp N = 𝟙 _ := by
  ext x; simp [tensorPermutationToFinsupp, finsuppToTensorPermutation]
def FinsuppRepMap {N N' : Rep.{0} k Γ} (p : N ⟶ N') : Rep.of (IntegralDuality.Top.finRho S N.ρ) ⟶ Rep.of (IntegralDuality.Top.finRho S N'.ρ) :=
  Rep.ofHom ⟨Finsupp.mapRange.linearMap p.hom.toLinearMap, fun g => by
    ext s v
    simp [IntegralDuality.Top.finRho, Rep.hom_comm_apply]⟩
theorem nat {N N' : Rep.{0} k Γ} (p : N ⟶ N') : (p ▷ permutationModuleRep k Γ S) ≫ tensorPermutationToFinsupp N' = tensorPermutationToFinsupp N ≫ FinsuppRepMap p := by
  ext x t
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, Finsupp.add_apply] at hu hv ⊢; rw [hu, hv]
  | tmul n y =>
    change te N' (p.hom n ⊗ₜ y) t = p.hom (te N (n ⊗ₜ y) t)
    simp [te, TensorProduct.finsuppScalarRight_apply_tmul_apply]
end IntegralDuality.CochainMapFunctoriality
namespace IntegralDuality.CochainMapFunctoriality
theorem transp {J A B : Type} [AddCommGroup A] [AddCommGroup B] {A' B' : J → Type} [∀ j, AddCommGroup (A' j)]
    [∀ j, AddCommGroup (B' j)] (e : A ≃+ B) (pA : ∀ j, A →+ A' j) (iA : ∀ j, A' j →+ A) (pB : ∀ j, B →+ B' j)
    (iB : ∀ j, B' j →+ B) (hA : ∀ j x, pA j (iA j x) = x) (hB : ∀ j y, pB j (iB j y) = y)
    (he : ∀ j x, e (iA j (pA j x)) = iB j (pB j (e x))) (hP : Function.Bijective fun (y : B) j => pB j y) :
    Function.Bijective fun (x : A) j => pA j x := by
  have iAinj : ∀ j, Function.Injective (iA j) := fun j a b h => by rw [← hA j a, h, hA]
  have iBinj : ∀ j, Function.Injective (iB j) := fun j a b h => by rw [← hB j a, h, hB]
  refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.pi pA)).2 fun x hx => ?_, fun z => ?_⟩
  · have h0 : ∀ j, pB j (e x) = 0 := fun j => iBinj j (by
      rw [← he, show pA j x = 0 from congrFun hx j, map_zero, map_zero, map_zero])
    have : e x = 0 := (injective_iff_map_eq_zero (AddMonoidHom.pi pB)).1 hP.1 _ (funext h0)
    exact (injective_iff_map_eq_zero e).1 e.injective _ this
  · obtain ⟨y, hy⟩ := hP.2 fun j => pB j (e (iA j (z j)))
    refine ⟨e.symm y, funext fun j => iAinj j (e.injective ?_)⟩
    rw [he, AddEquiv.apply_symm_apply, show pB j y = pB j (e (iA j (z j))) from congrFun hy j, ← he, hA]
end IntegralDuality.CochainMapFunctoriality
namespace IntegralDuality.CochainMapFunctoriality
open CategoryTheory MonoidalCategory IntegralDuality.TensorShortExact
open scoped Classical
variable {k Γ S : Type} [CommRing k] [Group Γ] [MulAction Γ S]
def inj {J : Type} (N : J → Rep.{0} k Γ) (j : J) : N j ⟶ piRep N :=
  Rep.ofHom ⟨LinearMap.single k (fun j => N j) j, fun g => by
    ext v i
    by_cases h : i = j
    · subst h; simp [piRho]
    · simp [piRho, h]⟩
theorem inj_proj {J : Type} (N : J → Rep.{0} k Γ) (j : J) : inj N j ≫ piProj N j = 𝟙 _ := by
  ext v; simp [inj, piProj]
def funRepMap {N N' : Rep.{0} k Γ} (q : N ⟶ N') : ArithmeticGroupCohomology.funRep S N ⟶ ArithmeticGroupCohomology.funRep S N' :=
  Rep.ofHom ⟨LinearMap.pi fun s => q.hom.toLinearMap ∘ₗ LinearMap.proj s, fun g => by
    ext f s
    simp [ArithmeticGroupCohomology.funRho, Rep.hom_comm_apply]⟩
theorem funRepMap_apply {N N' : Rep.{0} k Γ} (q : N ⟶ N') (f : S → N) (s : S) : (funRepMap q).hom f s = q.hom (f s) := rfl
theorem funRepMap_comp {N N' N'' : Rep.{0} k Γ} (q : N ⟶ N') (q' : N' ⟶ N'') : funRepMap (S := S) (q ≫ q') = funRepMap q ≫ funRepMap q' := rfl
theorem funRepMap_id (N : Rep.{0} k Γ) : funRepMap (S := S) (𝟙 N) = 𝟙 _ := rfl
theorem funRepMap_pi {J : Type} (N : J → Rep.{0} k Γ) :
    Function.Bijective fun (f : ArithmeticGroupCohomology.funRep S (piRep N)) j => (funRepMap (piProj N j)).hom f :=
  ⟨fun _ _ h => funext fun s => funext fun j => congrFun (congrFun h j) s,
   fun z => ⟨fun s j => z j s, rfl⟩⟩
end IntegralDuality.CochainMapFunctoriality
namespace IntegralDuality.CochainMapFunctoriality
open CategoryTheory IntegralDuality.TensorShortExact
open scoped Classical
variable {k Γ S : Type} [CommRing k] [Group Γ] [MulAction Γ S]
def phi {P : Rep.{0} k Γ} (E : P ⟶ P) : S → S → Module.End k P := fun σ τ => if σ = τ then E.hom.toLinearMap else 0
theorem phi_ker {P : Rep.{0} k Γ} (E : P ⟶ P) : IntegralDuality.Top.IsKer P.ρ (phi (S := S) E) where
  inv γ σ τ := by
    by_cases h : σ = τ
    · subst h
      simp only [phi, if_true]
      ext v
      simp [Rep.hom_comm_apply]
    · simp [phi, h]
  row σ := (Set.finite_singleton σ).subset fun τ h => by
    by_cases e : σ = τ
    · exact e.symm
    · exact absurd (if_neg e) h
  col τ := (Set.finite_singleton τ).subset fun σ h => by
    by_cases e : σ = τ
    · exact e
    · exact absurd (if_neg e) h
theorem phi_bd {Y : Type} [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) {P : Rep.{0} k Γ} (E : P ⟶ P) :
    X.Bd (phi (S := S) E) :=
  ⟨1, le_rfl, fun σ τ h ℓ x => by
    by_cases e : σ = τ
    · subst e; simp
    · exact absurd (if_neg e) h⟩
theorem phi_F {P : Rep.{0} k Γ} (E : P ⟶ P) : IntegralDuality.Top.IsFinsuppKernelMap (phi (S := S) E) (FinsuppRepMap E) := fun τ v σ => by
  change Finsupp.mapRange.linearMap E.hom.toLinearMap (Finsupp.single τ v) σ = _
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.single_apply]
  by_cases h : σ = τ
  · subst h; simp [phi]
  · simp [phi, h, Ne.symm h]
theorem phi_G {P : Rep.{0} k Γ} (E : P ⟶ P) : IntegralDuality.Top.IsFunctionKernelMap (phi (S := S) E) (funRepMap E) := fun f σ => by
  rw [finsum_eq_single _ σ fun τ hτ => by simp [phi, Ne.symm hτ]]
  simp only [phi, if_true]
  exact funRepMap_apply E f σ
end IntegralDuality.CochainMapFunctoriality
namespace IntegralDuality.CochainMapFunctoriality
open CategoryTheory
variable {k Γ Y : Type} [CommRing k] [Group Γ] [MulAction Γ Y]
theorem cm_comp (hL : MapLaw) (𝒮 : InvariantDownwardFamily Γ Y) {M M' M'' : Rep.{0} k Γ} (u : M ⟶ M') (u' : M' ⟶ M'') (q : ℕ)
    (x : Hcs 𝒮 M q) : coefMap InvariantDownwardFamily.all 𝒮 (u ≫ u') q x = coefMap InvariantDownwardFamily.all 𝒮 u' q (coefMap InvariantDownwardFamily.all 𝒮 u q x) :=
  hL.2.1 Γ Γ (Γ × Y) (Γ × Y) k InvariantDownwardFamily.all.fr 𝒮.fr InvariantDownwardFamily.all.fr 𝒮.fr M M'
    (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr u Γ (Γ × Y) InvariantDownwardFamily.all.fr 𝒮.fr M''
    (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr u' (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr (u ≫ u')
    (fun _ => rfl) (fun _ => rfl) q x
theorem cm_id (hL : MapLaw) (𝒮 : InvariantDownwardFamily Γ Y) (M : Rep.{0} k Γ) (q : ℕ) (x : Hcs 𝒮 M q) :
    coefMap InvariantDownwardFamily.all 𝒮 (𝟙 M) q x = x :=
  hL.1 Γ (Γ × Y) k InvariantDownwardFamily.all.fr 𝒮.fr M (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr (𝟙 M) q x (fun _ => rfl) (fun _ => rfl)
end IntegralDuality.CochainMapFunctoriality
end
end
