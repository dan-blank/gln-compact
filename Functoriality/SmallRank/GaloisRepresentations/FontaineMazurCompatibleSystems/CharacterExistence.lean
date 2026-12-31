import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.EmbeddingExponents
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {N n u l : ℕ} [Fact l.Prime]

theorem exists_crystalline_char_extending_inertia (h25 : WeilDeligneTheory.CMCharacterExistence) {M : Fld} (hM : Fd M) {I : Type} [Finite I] (P : I → Ideal Zb)
    (ψ : I → G → (Ol l)ˣ) (e : ℕ)
    (hm : ∀ i, (P i).IsMaximal ∧ Spl M (P i)) (hd : ∀ i i', Same (kp M) (P i) (P i') → i = i')
    (hl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i, Same (kp M) (P i) Q)
    (hψ : ∀ i, IsRep (loc M (P i)) (c1 (ψ i)) ∧ ((l : Zb) ∈ P i → PadicHodge.cris 1 l M (P i) (c1 (ψ i)))) :
    ∃ θ : G → (Ol l)ˣ, IsRep (Gal M) (c1 θ) ∧ (∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      ∀ i, ∀ g ∈ Ine (P i) ⊓ Gal M, θ g = ψ i g := by
  obtain ⟨E₀, hE, le, -⟩ := hM.2.1
  have E := hs.sup_eq hM hE le
  have := WeilDeligneTheory.A.exists_crystalline_character_split h25 (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) hM.1.tr hE P ψ ((2 * e : ℕ) : ℤ)
    (by push_cast; exact even_two_mul _) (fun i => ⟨(hm i).1, fun g hg => Gal_anti le ((hm i).2 hg)⟩) hd hl
    (by rw [E]; exact hψ)
  rw [E] at this
  obtain ⟨θ, a, b, -, d⟩ := this
  refine ⟨θ, a, fun s hs sn g hg => ?_, d⟩
  have := b s hs (fun z => sn (by rw [← E, Gal_sup]; exact ⟨hs, z⟩)) g hg
  rwa [zpow_natCast] at this

theorem t_const (hN : N.Prime) (φ₀ : Qb →+* ℂ) (ι : Ql l ≃+* ℂ) {Q : Ideal Zb} (hQ : Dec Q ≤ Gal (cyc N))
    {j j' : Qb →+* Ql l} (hj : PadicHodge.Ind j Q) (hj' : PadicHodge.Ind j' Q) :
    tC N φ₀ (ι.toRingHom.comp j) = tC N φ₀ (ι.toRingHom.comp j') := by
  obtain ⟨γ, hγ⟩ := (PadicHodge.trans l).conj Q j j' hj hj'
  have m : PadicHodge.res j γ ∈ Dec Q := by
    rw [← (PadicHodge.trans l).range Q j hj]
    exact ⟨γ, rfl⟩
  refine (embeddingExponent_eq_of_prime hN φ₀ _ fun z hz => ?_).symm
  have e : j' z = j z := by
    rw [hγ, ← PadicHodge.res_spec, mem_Gal_cyc.1 (hQ m) z hz]
  have := embeddingExponent_spec_of_prime hN φ₀ (ι.toRingHom.comp j) hz
  simpa [e] using this

theorem th_conj {L : Fld} (fL : Fd L) {θ : G → (Ol l)ˣ} {e : ℕ} (r : IsRep (Gal L) (c1 θ))
    (pl : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
      eps l g ^ e * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {g h : G} (hg : g ∈ Gal (kp L)) (hh : h ∈ Gal L) :
    (g ∈ Gal L → θ h = θ (g⁻¹ * h * g)) ∧
      (g ∉ Gal L → θ h = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h ^ (-(e : ℤ)) * (θ (g⁻¹ * h * g))⁻¹) := by
  refine ⟨fun m => (WeilDeligneTheory.A.hom_conj (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 r).1 m hh).symm, fun m => ?_⟩
  have y : g⁻¹ * h * g ∈ Gal L := hf.inv_conj_mem_gal_of_fd fL hg hh
  have p := pl g hg m _ y
  rw [show g * (g⁻¹ * h * g) * g⁻¹ = h by group, GaloisComparison.eps_conj] at p
  have u : WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h ^ e * (θ (g⁻¹ * h * g) * θ h) = 1 := by
    apply WeilDeligneTheory.A.uq_injective
    apply Units.ext
    simpa [WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter] using p
  set a := θ (g⁻¹ * h * g)
  set b := θ h
  set c := WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h ^ e with hc
  rw [zpow_neg, zpow_natCast]
  calc b = (c * a)⁻¹ * (c * (a * b)) := by group
    _ = c⁻¹ * a⁻¹ := by rw [u, mul_one, mul_inv]

end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {N n u : ℕ}

def wW (N n u : ℕ) (σ : ZMod N) (φ₀ f : Qb →+* ℂ) : ℤ := ((n : ℤ) - 1) * mm N n u (σ * tC N φ₀ f)

end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {n : ℕ}

section
variable {l : ℕ} [Fact l.Prime]

theorem psi_val (R : Rep n (Ol l)) (k : ℕ) (θ : G → (Ol l)ˣ) (g : G) :
    ((psiOf R k θ g : Ol l) : Ql l) = eps l g ^ k * (gen R g).val.det * ((θ g : Ol l) : Ql l)⁻¹ := by
  rw [← WeilDeligneTheory.A.coe_integralUnit_inclusion, psiOf, map_mul, map_mul, map_zpow, map_inv, Units.val_mul, Units.val_mul,
    Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter,
    coe_detChar_eq_det, zpow_natCast]

theorem c1_one {a : G → (Ol l)ˣ} {g : G} (h : c1 a g = 1) : a g = 1 := by
  have := congrArg (fun x : GL (Fin 1) (Ol l) => x.val 0 0) h
  apply Units.ext
  simpa [TensorProductLifting.dg] using this

theorem epsO_eq_one_of_mem_inertia {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) :
    WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g = 1 := by
  apply WeilDeligneTheory.A.uq_injective
  apply Units.ext
  simpa [WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter] using LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP hl hg

theorem psi_unr {L : Fld} {R : Rep n (Ol l)} {k : ℕ} {θ : G → (Ol l)ˣ} {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hR : Unram L P R) (hθ : Unram L P (c1 θ)) : Unram L P (c1 (psiOf R k θ)) := fun g hg => by
  have e : psiOf R k θ g = 1 := by
    rw [psiOf, epsO_eq_one_of_mem_inertia hP hl hg.1, c1_one (unram_c1_dl hR g hg), c1_one (hθ g hg)]
    simp
  ext i j
  simp [TensorProductLifting.dg, e]

theorem psi_pol {N k e : ℕ} {L : Fld} {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (fL : Fd L) (hr : IsRep (Gal L) R)
    (pol : IsPolarisedOnTraces₂ (N - 2) (kp L) L (eps l) (gen R)) (ι : Ql l ≃+* ℂ)
    (hθ : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    (ar : (N - n - 1) + 2 * k + 2 * e = n * (N - 2)) {s g : G} (hs : s ∈ Gal (kp L)) (hs' : s ∉ Gal L)
    (hg : g ∈ Gal L) :
    eps l g ^ (N - n - 1) * (((psiOf R k θ g : Ol l) : Ql l) * ((psiOf R k θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1 := by
  have hA := dl_polarisation fL.1 hr pol ι hs hs' hg
  have hB := hθ s hs hs' g hg
  have et : eps l (s * g * s⁻¹) = eps l g := by simpa using GaloisComparison.eps_conj l s⁻¹ g
  rw [coe_detChar_eq_det, coe_detChar_eq_det] at hA
  rw [psi_val, psi_val, et]
  set E := eps l g
  set D := (gen R g).val.det
  set D' := (gen R (s * g * s⁻¹)).val.det
  set a := ((θ g : Ol l) : Ql l)
  set b := ((θ (s * g * s⁻¹) : Ol l) : Ql l)
  have hT : (a * b)⁻¹ = E ^ (2 * e) := inv_eq_of_mul_eq_one_left hB
  calc E ^ (N - n - 1) * (E ^ k * D * a⁻¹ * (E ^ k * D' * b⁻¹))
      = E ^ (N - n - 1 + 2 * k) * (D * D') * (a * b)⁻¹ := by rw [mul_inv]; ring
    _ = E ^ (N - n - 1 + 2 * k + 2 * e) * (D * D') := by rw [hT]; ring
    _ = 1 := by rw [ar, hA]

theorem eps_inv {L : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (hφ : IsFrob L P φ) :
    eps l φ⁻¹ = ((GaloisComparison.qq L P : ℕ) : Ql l)⁻¹ := by
  have e := GaloisComparison.eps_mul l φ φ⁻¹
  rw [mul_inv_cancel, GaloisComparison.eps_one, LocalLiftingRing.B.eps_frob hP hl hφ] at e
  exact eq_inv_of_mul_eq_one_right e.symm
end

theorem psiOf_compatible {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] {ι : Ql l ≃+* ℂ} {ι' : Ql l' ≃+* ℂ} {L : Fld}
    {R : Rep n (Ol l)} {R' : Rep n (Ol l')} {k : ℕ} {θ : G → (Ol l)ˣ} {θ' : G → (Ol l')ˣ} {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hl' : (l' : Zb) ∉ P) {φ : G} (hφ : IsFrob L P φ)
    (hd : ι ((dl R φ⁻¹ : Ol l) : Ql l) = ι' ((dl R' φ⁻¹ : Ol l') : Ql l'))
    (ht : ι ((θ φ⁻¹ : Ol l) : Ql l) = ι' ((θ' φ⁻¹ : Ol l') : Ql l')) :
    ι ((psiOf R k θ φ⁻¹ : Ol l) : Ql l) = ι' ((psiOf R' k θ' φ⁻¹ : Ol l') : Ql l') := by
  rw [coe_detChar_eq_det, coe_detChar_eq_det] at hd
  rw [psi_val, psi_val, eps_inv hP hl hφ, eps_inv hP hl' hφ]
  simp only [map_mul, map_pow, map_inv₀, map_natCast, hd, ht]

end DworkFamily.CyclotomicEmbeddingExponent
end
end
