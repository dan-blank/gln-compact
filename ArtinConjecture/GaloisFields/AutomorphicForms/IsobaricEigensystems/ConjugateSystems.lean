import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.RegularAlgebraicForm
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped NumberField Topology Classical
open NumberField IsDedekindDomain Filter AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology (cohomologyBottomDegree)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.l1c

section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E]

theorem member_sum (F₀ : CharactersWithLocalConditions.Fld) [NumberField F₀] [IsCMField F₀] (hA : ArtinGalois.RCt.A2i) (hP : ArtinGalois.RCt.ParDAll)
    (σ : ℂ ≃+* ℂ) {N : ℕ} (hN : Odd N) (π : AutomorphicTensorProduct.CF E) (hm : π.rk ≤ N)
    (hR : (π.f.twAbs (((N : ℂ) - π.rk) / 2)).IsRegularAlgebraic) :
    ∃ L : Multiset (AutomorphicTensorProduct.CF E × ℝ), 1 ≤ L.card ∧ (∀ p ∈ L, p.1.f.Unitary) ∧
      ∀ᶠ v in cofinite, (∀ p ∈ L, (p.1.f.loc v).Sph) ∧ (AutomorphicTensorProduct.sat (π.f.loc v)).map σ =
        L.bind fun p => (AutomorphicTensorProduct.sat (p.1.f.loc v)).map fun a : ℂ => a * (((SymplecticTransfer.qv v) ^ (-p.2) : ℝ) : ℂ) := by
  set t : ℂ := ((N : ℂ) - π.rk) / 2 with ht
  let P : AutomorphicTensorProduct.CF E := AutomorphicTensorProduct.cf (π.f.twAbs t) π.2
  have hae : ∀ᶠ v in cofinite, ∀ x ∈ ({π, P} : AutomorphicTensorProduct.Isob E), (x.f.loc v).Sph := BaseChangeAndInduction.ae_sph BaseChangeAndInduction.Main.glob _
  have hfin := Filter.eventually_cofinite.1 hae
  obtain ⟨A, hr, hrk, -, hA'⟩ := cusp_conj F₀ hA hP π.2 (π.f.twAbs t) hR σ hfin.toFinset
    (fun w hw => (by simpa using hw : ∀ x ∈ ({π, P} : AutomorphicTensorProduct.Isob E), (x.f.loc w).Sph) P (by simp))
  choose u x hu hs using fun ρ : AutomorphicTensorProduct.CF E => unit_sat ρ
  refine ⟨A.map fun ρ => (u ρ, x ρ - ((N : ℝ) - π.rk) / 2), by simpa using hr, ?_, ?_⟩
  · intro p hp
    obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 hp
    exact hu ρ
  filter_upwards [hfin.eventually_cofinite_notMem, (Filter.eventually_all_finset A.toFinset).2 fun ρ _ => hs ρ] with v hv hva
  have hv' : v ∉ hfin.toFinset := by simpa using hv
  have hsp : ∀ x ∈ ({π, P} : AutomorphicTensorProduct.Isob E), (x.f.loc v).Sph := by simpa using hv
  obtain ⟨sA, hc⟩ := hA' v hv'
  refine ⟨fun p hp => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hp
    exact (hva ρ (Multiset.mem_toFinset.2 hρ)).1, ?_⟩
  have sP := hsp P (by simp)
  have sπ := hsp π (by simp)
  have hq : (SymplecticTransfer.qv v : ℂ) ^ t = (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ (N - π.rk) := by
    rw [← sqrt_pow, ht, Nat.cast_sub hm]
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  have eπ : AutomorphicTensorProduct.sat (π.f.loc v) =
      (AutomorphicTensorProduct.sat ((π.f.twAbs t).loc v)).map (· * (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ (N - π.rk)) := by
    rw [AutomorphicTensorProduct.sat_twAbs CyclicBaseChange.Top.inn π.2 t sπ sP, Multiset.map_map, ← hq]
    conv_lhs => rw [← Multiset.map_id' (AutomorphicTensorProduct.sat (π.f.loc v))]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp]
    rw [mul_comm _ a, mul_assoc, ← Complex.cpow_add _ _ q0, neg_add_cancel, Complex.cpow_zero, mul_one]
  rw [eπ, conj_member σ N π.rk hN hm v _ (AutomorphicTensorProduct.satI A v) (sat_n _ π.2 sP)
    (by rw [AutomorphicTensorProduct.card_isobaricSatake_of_spherical CyclicBaseChange.Top.inn sA, hrk]) (fun k hk => by
      have h := hc k hk
      simp only [if_pos (And.intro hv' (Finset.mem_Icc.1 hk))] at h
      exact h)]
  rw [AutomorphicTensorProduct.satI, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun ρ hρ => ?_
  rw [(hva ρ (Multiset.mem_toFinset.2 hρ)).2, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]
  rw [mul_assoc]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ v).le, ← Real.rpow_add (SymplecticTransfer.residueCard_pos₃ v), Nat.cast_sub hm]
  congr 2
  ring

end

theorem isTotallyComplex_of_le₁₀ {k K : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField K] [IsTotallyComplex k] (h : k ≤ K) :
    IsTotallyComplex K := by
  refine ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun hw => ?_⟩
  exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (w.comap (IntermediateField.inclusion h).toRingHom))
    (hw.comap _)

end ArtinGaloisProofs.l1c
