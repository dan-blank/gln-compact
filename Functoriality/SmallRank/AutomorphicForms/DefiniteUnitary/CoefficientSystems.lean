import Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.GoodPlaces
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace AutomorphyLifting
namespace IntegralAutomorphicCongruence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]
  (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} (𝒟 : UD0 𝒢 ι wt)

abbrev GlobalFunctionSpace : Type := 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l

variable {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

end
end IntegralAutomorphicCongruence
end AutomorphyLifting
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace AutomorphyLifting
namespace IntegralAutomorphicCongruence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]
  (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} (𝒟 : UD0 𝒢 ι wt)

theorem exists_eq_sum_smul_local_isotypic (x : 𝒟.X) (hxg : 𝒟.gd x) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) ∅ w) (hsm : SymplecticTransfer.Smooth ((𝒟.π x).loc w).π)
    (J : Subgroup (Gv w a)) (hJ : IsCompact (J : Set (Gv w a))) (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1})
    {f : GlobalFunctionSpace 𝒢 𝒟} (hf : f ∈ 𝒟.V x) (hK : ∀ h : J, 𝒢.D.act 𝒟.ξ w h f = ι.symm (η h : ℂ) • f) :
    ∃ (n : ℕ) (c : Fin n → Ql l) (φ : Fin n → (((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] GlobalFunctionSpace 𝒢 𝒟))
      (z : Fin n → ((𝒟.π x).loc w).Y), (∀ i, z i ∈ DefiniteUnitaryGroup.Iso' ((𝒟.π x).loc w).π J η) ∧
      (∀ i h y, φ i (((𝒟.π x).loc w).π h y) = 𝒢.D.act 𝒟.ξ w h (φ i y)) ∧
      f = ∑ i, c i • φ i (z i) := by
  set ρ := (𝒟.π x).loc w
  obtain ⟨n, c, s, hs⟩ := Submodule.mem_span_set'.1 (𝒟.loc x w hxg hgd hf)
  have hsp : ∀ i, ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] GlobalFunctionSpace 𝒢 𝒟, (∀ h y, φ (ρ.π h y) = 𝒢.D.act 𝒟.ξ w h (φ y)) ∧
      ∃ y, (s i : GlobalFunctionSpace 𝒢 𝒟) = φ y := fun i => by
    obtain ⟨φ, -, h2, y, hy⟩ := (s i).2
    exact ⟨φ, h2, y, hy⟩
  choose φ hφ y hy using hsp
  obtain ⟨Q, _, _, q, hq⟩ := DefiniteUnitaryGroup.avgη (ρ := ρ.π) J hJ η hη (Finset.univ.image y)
    fun y' _ => (hsm y').preimage continuous_subtype_val
  set N : ℕ := Fintype.card Q
  have N0 : (N : Ql l) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨n, c, φ, fun i => (N : ℂ)⁻¹ • ∑ c, ((η (q c))⁻¹ : ℂˣ) • ρ.π (q c) (y i), fun i => ?_, hφ, ?_⟩
  · exact Submodule.smul_mem _ _ (hq _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · have hN : ι.symm.toRingHom ((N : ℂ)⁻¹) = (N : Ql l)⁻¹ := by simp
    have e : ∀ i, φ i ((N : ℂ)⁻¹ • ∑ c, ((η (q c))⁻¹ : ℂˣ) • ρ.π (q c) (y i)) =
        (N : Ql l)⁻¹ • ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') (φ i (y i)) :=
      fun i => by
      rw [LinearMap.map_smulₛₗ, hN, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Units.smul_def, LinearMap.map_smulₛₗ, hφ]; rfl
    have key : ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') f =
        ∑ i, c i • ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') (φ i (y i)) := by
      rw [← hs]; simp only [map_sum, map_smul, hy, Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c' _ => smul_comm _ _ _
    have hsumf : ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') f = N • f := by
      rw [Finset.sum_congr rfl fun c' _ => by rw [hK, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul],
        Finset.sum_const, Finset.card_univ]
    calc f = (N : Ql l)⁻¹ • ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') f := by
          rw [hsumf, ← Nat.cast_smul_eq_nsmul (Ql l), smul_smul, inv_mul_cancel₀ N0, one_smul]
      _ = _ := by
          rw [key, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [e, smul_comm]

theorem exists_ne_zero_mem_local_isotypic (x : 𝒟.X) (hxg : 𝒟.gd x) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) ∅ w) (hsm : SymplecticTransfer.Smooth ((𝒟.π x).loc w).π)
    (J : Subgroup (Gv w a)) (hJ : IsCompact (J : Set (Gv w a))) (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1})
    {f : GlobalFunctionSpace 𝒢 𝒟} (hf : f ∈ 𝒟.V x) (h0 : f ≠ 0) (hK : ∀ h : J, 𝒢.D.act 𝒟.ξ w h f = ι.symm (η h : ℂ) • f) :
    ∃ z ∈ DefiniteUnitaryGroup.Iso' ((𝒟.π x).loc w).π J η, z ≠ 0 := by
  obtain ⟨n, c, φ, z, hz, hφ, rfl⟩ := exists_eq_sum_smul_local_isotypic 𝒢 𝒟 x hxg hgd hsm J hJ η hη hf hK
  by_contra hc
  push Not at hc
  apply h0
  exact Finset.sum_eq_zero fun i _ => by rw [hc _ (hz i), map_zero, smul_zero]

variable {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

theorem act_eq_self_of_mem_SJ (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') {f : GlobalFunctionSpace 𝒢 𝒟} (hf : f ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η)
    (h : Gv w a) (hh : h ∈ Kx w a) : 𝒢.D.act 𝒟.ξ w h f = f := by
  have p1 : ∀ w' ∈ Q, 𝒢.D.p w' (𝒢.D.i w h) = 1 := fun w' hw' =>
    𝒢.D.po w w' hgd (hA.1 w' hw').1 (hap w' hw') h
  have hm : 𝒢.D.i w h ∈ 𝒢.D.levelAtPlaces Q J :=
    (mem_levelSubgroup₂ 𝒢 Q J _).2 ⟨𝒢.D.iU w hgd h hh, fun w' hw' => by rw [p1 w' hw']; exact one_mem _⟩
  have e : ∏ w' ∈ Q, η w' (𝒢.D.p w' (𝒢.D.i w h)⁻¹) = 1 :=
    Finset.prod_eq_one fun w' hw' => by rw [map_inv, p1 w' hw', inv_one]; exact (hA.1 w' hw').2.2.1
  funext x
  have : levelCoefficientSystem 𝒢 𝒟.ξ Q η (𝒢.D.i w h) *ᵥ f (x * 𝒢.D.i w h) = f x := hf.2 _ hm x
  rw [levelCoefficientSystem, e, one_smul, DefiniteUnitaryGroupDatum.τ, rho_i 𝒢 w hgd] at this
  simpa [Fac.act, sh] using this

theorem sph_out (x : 𝒟.X) (hxg : 𝒟.gd x) {w : Pl K} {P : Ideal Zb} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η)
    (hx : 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) (hgd : Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') (hov : Ov w P) : PolarisedDeformation.Sph (𝒟.π x) P := by
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨z, hz, z0⟩ := exists_ne_zero_mem_local_isotypic 𝒢 𝒟 x hxg hgd (RankinSelbergTheory.GammaVerticalStrips.good (𝒟.π x) w).1 (Kx w a) isCompact_maximalCompact₅ 1
    (by simp only [MonoidHom.one_apply, Set.setOf_true]; exact isOpen_univ) hf.1 h0 fun h => by rw [act_eq_self_of_mem_SJ 𝒢 𝒟 hA hgd hap hf.2 h h.2]; simp
  refine ⟨hov.1, ?_⟩
  rw [pt_v hov.1 hov]
  refine ⟨z, z0, fun k hk => ?_⟩
  rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk
  simpa using hz ⟨k, hk⟩

theorem iso_q (x : 𝒟.X) (hxg : 𝒟.gd x) {w : Pl K} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η)
    (hx : 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) (hw : w ∈ Q) (hJc : IsCompact (J w : Set (Gv w a))) :
    ∃ z ≠ 0, ∀ h ∈ J w, ((𝒟.π x).loc w).π h z = ι (η w h) • z := by
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨hgd, hJK, h1, hmul, m, hKc, hKc1⟩ := hA.1 w hw
  have hinv : ∀ h ∈ J w, η w h * η w h⁻¹ = 1 := fun h hh => by
    rw [← hmul _ hh _ (inv_mem hh), mul_inv_cancel, h1]
  let η' : J w →* ℂˣ :=
    { toFun := fun k => Units.mk0 (ι (η w k)) fun e => by
        have := hinv k k.2; rw [(map_eq_zero_iff ι ι.injective).1 e, zero_mul] at this; exact zero_ne_one this
      map_one' := by ext; simp [h1]
      map_mul' := fun k k' => by ext; simp [hmul _ k.2 _ k'.2] }
  have hη' : IsOpen {k | η' k = 1} := by
    have hsub : (PrincipalCongruenceSubgroup₅ w a m).subgroupOf (J w) ≤ η'.ker := fun k hk => by
      rw [MonoidHom.mem_ker]; ext; simp [η', hKc1 _ (Subgroup.mem_subgroupOf.1 hk)]
    have := Subgroup.isOpen_mono hsub ((isOpen_principalCongruenceSubgroup m).preimage continuous_subtype_val)
    have e : {k | η' k = 1} = (η'.ker : Set (J w)) := by ext k; exact MonoidHom.mem_ker.symm
    rw [e]; exact this
  have hact : ∀ h : J w, 𝒢.D.act 𝒟.ξ w h f = ι.symm (η' h : ℂ) • f := fun h => by
    have p1 : ∀ w' ∈ Q, w' ≠ w → 𝒢.D.p w' (𝒢.D.i w h) = 1 := fun w' hw' ne =>
      𝒢.D.po w w' hgd (hA.1 w' hw').1 (hA.2 w hw w' hw' ne.symm) h
    have hm : 𝒢.D.i w h ∈ 𝒢.D.levelAtPlaces Q J := (mem_levelSubgroup₂ 𝒢 Q J _).2 ⟨𝒢.D.iU w hgd h (hJK h.2), fun w' hw' => by
      by_cases e : w' = w
      · subst e; rw [𝒢.D.pi w' hgd]; exact h.2
      · rw [p1 w' hw' e]; exact one_mem _⟩
    have e : ∏ w' ∈ Q, η w' (𝒢.D.p w' (𝒢.D.i w h)⁻¹) = η w (h : Gv w a)⁻¹ := by
      rw [Finset.prod_eq_single w (fun w' hw' ne => by rw [map_inv, p1 w' hw' ne, inv_one]; exact (hA.1 w' hw').2.2.1)
        (fun h' => absurd hw h'), map_inv, 𝒢.D.pi w hgd]
    have key : ∀ x, η w (h : Gv w a)⁻¹ • (𝒢.D.act 𝒟.ξ w h f x) = f x := fun x => by
      have : levelCoefficientSystem 𝒢 𝒟.ξ Q η (𝒢.D.i w h) *ᵥ f (x * 𝒢.D.i w h) = f x := hf.2.2 _ hm x
      rw [levelCoefficientSystem, e, DefiniteUnitaryGroupDatum.τ, rho_i 𝒢 w hgd, Matrix.smul_mulVec] at this
      simpa [Fac.act, sh] using this
    have hv : ι.symm (η' h : ℂ) = η w h := by simp [η']
    rw [hv]
    funext x
    rw [Pi.smul_apply, ← key x, smul_smul, hinv _ h.2, one_smul]
  obtain ⟨z, hz, z0⟩ := exists_ne_zero_mem_local_isotypic 𝒢 𝒟 x hxg hgd (RankinSelbergTheory.GammaVerticalStrips.good (𝒟.π x) w).1 (J w) hJc η' hη' hf.1 h0 hact
  exact ⟨z, z0, fun h hh => hz ⟨h, hh⟩⟩

end
end IntegralAutomorphicCongruence
end AutomorphyLifting
end
