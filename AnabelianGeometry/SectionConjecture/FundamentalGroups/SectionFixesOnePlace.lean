import AnabelianGeometry.SectionConjecture.FundamentalGroups.FiniteRamification

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical Cardinal
open Filter Module NumberField IsDedekindDomain

theorem BEnd.trdeg_le {K Y L : Type} [Field K] [Field Y] [Field L] [Algebra K Y] [Algebra Y L] [Algebra K L] [IsScalarTower K Y L]
    [Algebra.IsAlgebraic Y L] (hY : IsCurve K Y) : Algebra.trdeg K L ≤ 1 := by
  obtain ⟨u, -, hu⟩ := hY.finite
  have h : Algebra.IsAlgebraic (Algebra.adjoin K {u}) Y := IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  rw [← trdeg_add_eq K Y (A := L), trdeg_eq_zero (R := Y) (A := L), add_zero]
  simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({u} : Set Y)

theorem BEnd.eq_top {K T L : Type} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L] (h : Algebra.trdeg K L ≤ 1)
    (φ : T →ₐ[K] L) {t : T} (ht : Transcendental K t) (c : ValuationSubring L) (hc : c.comap φ.toRingHom = ⊤) : c = ⊤ := by
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower K T L := .of_algebraMap_eq fun a => (φ.commutes a).symm
  have : Algebra.Transcendental K T := ⟨t, ht⟩
  have h0 : Algebra.trdeg T L = 0 := by
    by_contra h0
    have h1 := add_le_add (Cardinal.one_le_iff_ne_zero.2 (trdeg_pos K T).ne') (Cardinal.one_le_iff_ne_zero.2 h0)
    rw [trdeg_add_eq] at h1
    have := h1.trans h
    norm_num at this
  have := trdeg_eq_zero_iff.1 h0
  have hm (a : T) : φ.toRingHom a ∈ c.toSubring := (hc.symm ▸ trivial : a ∈ c.comap φ.toRingHom)
  let _ : Algebra T c := (φ.toRingHom.codRestrict c.toSubring hm).toAlgebra
  have : IsScalarTower T c L := .of_algebraMap_eq fun _ => rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : IsIntegral c x := (Algebra.IsIntegral.isIntegral (R := T) x).tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2

theorem BEnd.fixes (hM : M) {K Y : Type} [Field K] [CharZero K] [Field Y] [Algebra K Y] {S : Set (ValuationSubring Y)}
    (hK : #K ≤ 𝔠) (hY : IsCurve K Y) (hS : S.Finite) (hS' : ∀ v ∈ S, IsPlace K v)
    (hn : ∃ x y : geo K Y (unr K Y S), x * y ≠ y * x) (c : ValuationSubring (unr K Y S)) (hc : c.comap (algebraMap Y _) ∈ S)
    (γ : FundamentalGroupOutside K Y S) (hγ : (stab Y c ⊓ geo K Y _).map (MulAut.conj γ).toMonoidHom = stab Y c ⊓ geo K Y _) (x) : γ x ∈ c ↔ x ∈ c := by
  have hg (g δ : FundamentalGroupOutside K Y S) (hδ : δ ∈ geo K Y (unr K Y S)) : g * δ * g⁻¹ ∈ geo K Y (unr K Y S) := by
    rw [geo, mem_fixingSubgroup_iff] at hδ ⊢
    intro y hy
    rw [mul_smul, mul_smul, hδ (g⁻¹ • y) (IsAlgebraic.algHom ((g⁻¹).restrictScalars K).toAlgHom hy), smul_inv_smul]
  have e : c.comap γ.toAlgHom.toRingHom = c := by
    refine hM.cusp K Y S _ _ hK hY hS hS' hn ?_ hc ?_
    · convert hc using 1
      ext y
      simp
    · ext δ
      have h1 : δ ∈ stab Y (c.comap γ.toAlgHom.toRingHom) ↔ γ * δ * γ⁻¹ ∈ stab Y c := by
        constructor
        · intro h y
          simpa using h (γ⁻¹ y)
        · intro h y
          simpa using h (γ y)
      have h2 : δ ∈ geo K Y (unr K Y S) ↔ γ * δ * γ⁻¹ ∈ geo K Y (unr K Y S) :=
        ⟨hg γ δ, fun h => by simpa [mul_assoc] using hg γ⁻¹ _ h⟩
      rw [Subgroup.mem_inf, h1, h2, ← Subgroup.mem_inf, ← hγ]
      rw [show γ * δ * γ⁻¹ = (MulAut.conj γ).toMonoidHom δ from rfl, Subgroup.mem_map_iff_mem (MulAut.conj γ).injective, hγ]
  exact (SetLike.ext_iff.1 e x)

end SectionsAndComplements.FunctionField₂
