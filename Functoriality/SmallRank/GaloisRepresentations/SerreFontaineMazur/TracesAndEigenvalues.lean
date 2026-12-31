import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Functoriality.SmallRank.LFunctions.ArtinConjecture.TrivialityCriterion
import Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Functoriality.SmallRank.Statements.SerreFontaineMazur.SerreFiniteFlat
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.Se
variable {l : ℕ} [Fact l.Prime]

theorem res_tr {H : Subgroup G} {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} (h : DualRed H R r) (hr : IsHom H r) {φ : G}
    (hφ : φ ∈ H) : ‖(gen R φ⁻¹).val.trace - ((r φ).val.trace.val : Ql l)‖ < 1 := by
  obtain ⟨i, X, e⟩ := h
  have hv : (r φ⁻¹)⁻¹ = r φ := by rw [EllipticTateModule.BigImagePersistence.hom_inv hr hφ, inv_inv]
  have e1 := e φ⁻¹ (inv_mem hφ)
  rw [hv] at e1
  have t := congrArg Matrix.trace e1
  rw [Matrix.trace_units_conj] at t
  set c := (r φ).val.trace with hc
  have t2 : ((((r φ).val)ᵀ).map i).trace = i c := by
    rw [hc, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; rfl
  have t1 : (red R φ⁻¹).val.trace = residue (Ol l) (R φ⁻¹).val.trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; rfl
  have ic : i c = ((c.val : ℕ) : kl l) := by
    rw [← map_natCast i, ZMod.natCast_zmod_val]
  have := TotallyRealModularity.Pg.norm_lt (l := l) (x := (R φ⁻¹).val.trace - ((c.val : ℕ) : Ol l)) (by
    rw [map_sub, ← t1, t, t2, ic, map_natCast, sub_self])
  have g1 : (gen R φ⁻¹).val.trace = (((R φ⁻¹).val.trace : Ol l) : Ql l) := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]; rfl
  have g2 : ((((R φ⁻¹).val.trace - ((c.val : ℕ) : Ol l) : Ol l)) : Ql l) =
      (((R φ⁻¹).val.trace : Ol l) : Ql l) - ((c.val : ℕ) : Ql l) := by
    have a := map_sub (algebraMap (Ol l) (Ql l)) (R φ⁻¹).val.trace ((c.val : ℕ) : Ol l)
    rw [map_natCast] at a
    exact a
  rw [g1, ← g2]
  exact this

theorem tr_hp {K : Fld} [NumberField K] {π : Cusp K (Fin 2)} {P : Ideal Zb} {hP : P.IsMaximal} {ι : Ql l ≃+* ℂ}
    {A : Matrix (Fin 2) (Fin 2) (Ql l)} (h : A.charpoly.map ι.toRingHom = hp2 π P hP) :
    ((√(GaloisComparison.qq K P) : ℝ) : ℂ) * (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).sum = ι A.trace := by
  have h1 := congrArg Polynomial.nextCoeff h
  rw [Polynomial.nextCoeff_map ι.injective, hp2] at h1
  set c := ((√(GaloisComparison.qq K P) : ℝ) : ℂ)
  have e : (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).map (fun α : ℂ => X - C (c * α)) =
      ((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).map fun α => c * α).map fun x => X - C x := by
    rw [Multiset.map_map]; rfl
  rw [e, Polynomial.multiset_prod_X_sub_C_nextCoeff, Multiset.sum_map_mul_left, Multiset.map_id'] at h1
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, map_neg]
  have : ι A.charpoly.nextCoeff = -(c * (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).sum) := h1
  rw [this, neg_neg]

section
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

theorem eig_of (M : NumberFieldGaloisModel F k σ τ e) {π : Cusp k (Fin 2)} {φ : GT.G F → ℂ}
    (hF : ∀ (v : Pl F) (u : Pl k), (∀ x, x ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal) →
      (π.loc u).Sph → IsSphericalHeckeEigenvector φ v ((√(q u) : ℝ) * (RamanujanSelberg.satR π u).sum))
    {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {B : Finset ℕ}
    (hB : ∀ P hP, Off B P → PolarisedDeformation.Sph π P ∧ PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι k P R (hp2 π P hP)) :
    ∀ᶠ v : Pl F in cofinite, ∃ c, IsSphericalHeckeEigenvector φ v c ∧ ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v,
      c = ι (gen R (Tm M Φ.σ)⁻¹).val.trace := by
  let f : 𝓞 F ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv σ.symm
  have ev : ∀ᶠ u : Pl k in cofinite, ∀ p ∈ B, p.Prime → (p : 𝓞 k) ∉ u.asIdeal :=
    LocalLanglandsCorrespondence.pg.ev_of_off fun P hP o p hp pr m => o p hp pr (by
      have m' : (p : 𝓞 k) ∈ P.under (𝓞 k) := m
      rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at m')
  filter_upwards [(ArtinSatoTate.Tr.plE f).injective.tendsto_cofinite.eventually ev] with v hv
  set u : Pl k := ArtinSatoTate.Tr.plE f v with hu0
  have rel : ∀ x, x ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal := fun x => Iff.rfl
  have off : ∀ P : Ideal Zb, P.under (𝓞 k) = u.asIdeal → Off B P := fun P hu p hp pr m => hv p hp pr (by
    rw [← hu, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact m)
  have sph : (π.loc u).Sph := by
    have ov : (WeilDeligneTheory.ptV k u).P.under (𝓞 k) = u.asIdeal := (WeilDeligneTheory.ptV k u).ov
    obtain ⟨⟨hP, hs⟩, -⟩ := hB (WeilDeligneTheory.ptV k u).P (WeilDeligneTheory.ptV k u).max (off _ ov)
    rwa [HilbertGaloisRepresentation.ContragredientRepresentation.pt_v (L := k) _ hP ov] at hs
  refine ⟨_, hF v u rel sph, fun Φ => ?_⟩
  have := Φ.prime
  have hq : (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Φ.P).IsPrime := Ideal.comap_isPrime _ _
  have hu := HilbertGaloisRepresentation.ContragredientRepresentation.under_Pm_eq σ.symm τ.symm (h_of M) (v' := u) rfl Φ.P Φ.lies
  have hm := HilbertGaloisRepresentation.ContragredientRepresentation.isMaximal_of_under_eq _ hu
  have hpv := HilbertGaloisRepresentation.ContragredientRepresentation.pt_v _ hm hu
  have hqq := HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ _ hu
  obtain ⟨-, -, fr⟩ := hB _ hm (off _ hu)
  have h0 := tr_hp (fr _ (HilbertGaloisRepresentation.ContragredientRepresentation.T_frob σ.symm τ.symm (h_of M) rfl Φ))
  rw [hpv, hqq] at h0
  exact h0

theorem pulledBackClosureIdeal_liesOver (M : NumberFieldGaloisModel F k σ τ e) {P : Ideal Zb} {u : Pl k} (hu : P.under (𝓞 k) = u.asIdeal) :
    (PulledBackClosureIdeal τ P).LiesOver (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u).asIdeal := by
  refine ⟨Ideal.ext fun x => ?_⟩
  have e1 : HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm (algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) x) =
      algebraMap (𝓞 k) Zb ((RingOfIntegers.mapRingEquiv σ).symm x) :=
    RingOfIntegers.ext (h_of M (x : F))
  show (RingOfIntegers.mapRingEquiv σ).symm x ∈ u.asIdeal ↔ HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm (algebraMap _ _ x) ∈ P
  rw [e1, ← hu, Ideal.under_def, Ideal.mem_comap]
end

section
open HilbertGaloisRepresentation.ContragredientRepresentation
variable {K : Type} [Field K]

def swapMatrix₃ : GL (Fin 2) K := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
  by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

theorem swap_conj_apply_one_zero (N : GL (Fin 2) K) : (swapMatrix₃ * N * swapMatrix₃⁻¹).val 1 0 = N.val 0 1 := by
  have : (swapMatrix₃ * N * swapMatrix₃⁻¹).val = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * N.val * !![0, 1; 1, 0] := rfl
  rw [this]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem swap_conj_apply_zero_zero (N : GL (Fin 2) K) : (swapMatrix₃ * N * swapMatrix₃⁻¹).val 0 0 = N.val 1 1 := by
  have : (swapMatrix₃ * N * swapMatrix₃⁻¹).val = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * N.val * !![0, 1; 1, 0] := rfl
  rw [this]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem invTranspose_mul₄ (a b : GL (Fin 2) K) : invTranspose₂ (a * b) = invTranspose₂ a * invTranspose₂ b := by
  ext1; simp [invTranspose_val₃, _root_.mul_inv_rev, Matrix.transpose_mul]

theorem invTranspose_inv₃ (a : GL (Fin 2) K) : invTranspose₂ a⁻¹ = (invTranspose₂ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← invTranspose_mul₄]
  ext1; simp [invTranspose_val₃]

theorem tri_inv {D : GL (Fin 2) K} (h : D.val 1 0 = 0) : (D⁻¹).val 1 0 = 0 ∧ (D⁻¹).val 1 1 = (D.val 1 1)⁻¹ := by
  have m : D.val * (D⁻¹).val = 1 := by simp
  have a := congrFun (congrFun m 1) 0
  have b := congrFun (congrFun m 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, zero_mul, zero_add, Matrix.one_apply] at a b
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at a b
  have d0 : D.val 1 1 ≠ 0 := left_ne_zero_of_mul_eq_one b
  exact ⟨(mul_eq_zero.1 a).resolve_left d0, eq_inv_of_mul_eq_one_right b⟩

theorem conj_dual (X₀ Y A B : GL (Fin 2) K) (hB : B = Y * invTranspose₂ A * Y⁻¹) :
    (swapMatrix₃ * invTranspose₂ X₀ * Y⁻¹) * B * (swapMatrix₃ * invTranspose₂ X₀ * Y⁻¹)⁻¹ = swapMatrix₃ * invTranspose₂ (X₀ * A * X₀⁻¹) * swapMatrix₃⁻¹ := by
  rw [hB, invTranspose_mul₄, invTranspose_mul₄, invTranspose_inv₃]
  group
end

theorem far_inv {d : Ql l} (h : ¬ ‖d ^ 2 - 1‖ < 1) : ¬ ‖d⁻¹ ^ 2 - 1‖ < 1 := fun c => h (by
  have n1 : ‖d⁻¹ ^ 2‖ = 1 := by
    have a : ‖d⁻¹ ^ 2‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (d⁻¹ ^ 2 - 1) 1
      simp only [sub_add_cancel, norm_one] at this
      exact this.trans (max_le c.le le_rfl)
    have b : 1 ≤ ‖d⁻¹ ^ 2‖ := by
      by_contra hn
      have := IsUltrametricDist.norm_add_le_max (d⁻¹ ^ 2) (-(d⁻¹ ^ 2 - 1))
      simp only [norm_neg] at this
      rw [show d⁻¹ ^ 2 + -(d⁻¹ ^ 2 - 1) = 1 by ring, norm_one] at this
      exact absurd this (not_le.2 (max_lt (not_le.1 hn) c))
    exact le_antisymm a b
  have d0 : d ≠ 0 := fun e => by simp [e] at n1
  have e : d ^ 2 - 1 = -(d ^ 2) * (d⁻¹ ^ 2 - 1) := by field_simp; ring
  have n2 : ‖d ^ 2‖ = 1 := by
    have : ‖d ^ 2‖ * ‖d⁻¹ ^ 2‖ = 1 := by rw [← norm_mul, ← mul_pow, mul_inv_cancel₀ d0]; simp
    rwa [n1, mul_one] at this
  rw [e, norm_mul, norm_neg, n2, one_mul]
  exact c)
end TotallyRealModularity.Se
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.Se
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F} {p : ℕ} [Fact p.Prime]

theorem full_of (M : NumberFieldGaloisModel F k σ τ e) {A : Type} [CommRing A] {r : Γ F →* GL (Fin 2) A}
    (h : ∀ s : GL (Fin 2) A, s.val.det = 1 → s ∈ r.range) (s : GL (Fin 2) A) (hs : s.val.det = 1) :
    ∃ g ∈ Gal k, r (e g) = s := by
  obtain ⟨γ, rfl⟩ := h s hs
  exact ⟨Tm M γ, galoisTransport_mem M γ, by rw [e_T M]⟩

theorem rep_loc {R : Rep 2 (Ol p)} {P : Ideal Zb} (h : IsRep (Gal k) R) : IsRep (loc k P) R :=
  ⟨fun a ha b hb => h.1 a ha.2 b hb.2, h.2.mono fun _ hg => hg.2⟩

theorem gen_one {R : Rep 2 (Ol p)} {g : G} (h : gen R g = 1) : R g = 1 := by
  apply Units.ext
  have : (R g).val.map (algebraMap (Ol p) (Ql p)) = (1 : Matrix (Fin 2) (Fin 2) (Ol p)).map (algebraMap (Ol p) (Ql p)) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrArg Units.val h
  exact Matrix.map_injective (f := algebraMap (Ol p) (Ql p)) Subtype.val_injective this

theorem det_dual {ρ : Rep 2 (Ql p)} {R : Rep 2 (Ol p)} {Y : GL (Fin 2) (Ql p)} {g : G}
    (hd : (ρ g).val.det = eps p g) (hY : (gen R g).val = Y.val * ((ρ g)⁻¹.val)ᵀ * Y⁻¹.val) :
    eps p g * (gen R g).val.det = 1 := by
  rw [hY, Matrix.det_units_conj, Matrix.det_transpose, ← hd, ← Matrix.det_mul]
  simp

theorem gen_eq {ρ : Rep 2 (Ql p)} {R : Rep 2 (Ol p)} {Y : GL (Fin 2) (Ql p)} {g : G}
    (hY : (gen R g).val = Y.val * ((ρ g)⁻¹.val)ᵀ * Y⁻¹.val) : gen R g = Y * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ (ρ g) * Y⁻¹ :=
  Units.ext hY

theorem tri_of {ρ : Rep 2 (Ql p)} {R : Rep 2 (Ol p)} {Y X₀ : GL (Fin 2) (Ql p)} {H I : Subgroup G} (hI : I ≤ H)
    (hY : ∀ g ∈ H, (gen R g).val = Y.val * ((ρ g)⁻¹.val)ᵀ * Y⁻¹.val)
    (h1 : ∀ g ∈ H, (X₀ * ρ g * X₀⁻¹).val 1 0 = 0) (h2 : ∀ g ∈ I, (X₀ * ρ g * X₀⁻¹).val 1 1 = 1)
    (h3 : ∃ g ∈ H, ¬ ‖(X₀ * ρ g * X₀⁻¹).val 1 1 ^ 2 - 1‖ < 1) : ∃ X : GL (Fin 2) (Ql p),
    (∀ g ∈ H, (X * gen R g * X⁻¹).val 1 0 = 0) ∧ (∀ g ∈ I, (X * gen R g * X⁻¹).val 0 0 = 1) ∧
    ∃ g ∈ H, ¬ ‖(X * gen R g * X⁻¹).val 0 0 ^ 2 - 1‖ < 1 := by
  have key : ∀ g ∈ H, (swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹ * gen R g * (swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹)⁻¹).val 0 0 =
      ((X₀ * ρ g * X₀⁻¹).val 1 1)⁻¹ ∧ (swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹ * gen R g * (swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹)⁻¹).val 1 0 = 0 := by
    intro g hg
    rw [conj_dual X₀ Y (ρ g) _ (gen_eq (hY g hg)), swap_conj_apply_zero_zero, swap_conj_apply_one_zero]
    obtain ⟨a, b⟩ := tri_inv (h1 g hg)
    exact ⟨b, a⟩
  refine ⟨swapMatrix₃ * HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ X₀ * Y⁻¹, fun g hg => (key g hg).2, fun g hg => ?_, ?_⟩
  · rw [(key g (hI hg)).1, h2 g hg, inv_one]
  · obtain ⟨g, hg, h⟩ := h3
    exact ⟨g, hg, by rw [(key g hg).1]; exact far_inv h⟩
theorem fin_of (M : NumberFieldGaloisModel F k σ τ e) {ρ : Γ F →* GL (Fin 2) (Ql p)} {R : Rep 2 (Ol p)} {Y : GL (Fin 2) (Ql p)}
    (unr : ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime →
      P.LiesOver v.asIdeal → ∀ σ : Γ F, (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P) → ρ σ = 1)
    (hY : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P R := by
  have ev : ∀ᶠ u : Pl k in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime →
      P.LiesOver (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u).asIdeal → ∀ σ : Γ F,
      (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P) → ρ σ = 1 :=
    (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ)).injective.tendsto_cofinite.eventually unr
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev ev
  refine ⟨B, fun P hP o g hg => gen_one ?_⟩
  have hu : P.under (𝓞 k) = (pl k P hP).asIdeal := rfl
  have h1 : ρ (e g) = 1 := hB P hP o (PulledBackClosureIdeal τ P) (Ideal.comap_isPrime _ _) (pulledBackClosureIdeal_liesOver M hu) (e g)
    (smul_sub_mem_of_galoisTransport_mem_inertia M _ P (by rw [T_e M hg.2]; exact hg.1))
  apply Units.ext
  rw [hY g hg.2, h1]
  simp

theorem tri_dual (M : NumberFieldGaloisModel F k σ τ e) {ρ : Γ F →* GL (Fin 2) (Ql p)} {R : Rep 2 (Ol p)} {Y : GL (Fin 2) (Ql p)}
    {P : Ideal Zb} (ord : Ordinary p ρ (fun z => ¬ ‖z - 1‖ < 1)) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (hY : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val) : ∃ X : GL (Fin 2) (Ql p),
    (∀ g ∈ loc k P, (X * gen R g * X⁻¹).val 1 0 = 0) ∧ (∀ g ∈ Ine P ⊓ Gal k, (X * gen R g * X⁻¹).val 0 0 = 1) ∧
    ∃ g ∈ loc k P, ¬ ‖(X * gen R g * X⁻¹).val 0 0 ^ 2 - 1‖ < 1 := by
  obtain ⟨X₀, a, b, c⟩ := ord_tr M ord hP hp
  exact tri_of (ρ := fun g => ρ (e g)) (H := loc k P) (I := Ine P ⊓ Gal k) (fun g hg => ⟨Ine_le_Dec P hg.1, hg.2⟩) (fun g hg => hY g hg.2) a b c

theorem tr_gen (M : NumberFieldGaloisModel F k σ τ e) {ρ : Γ F →* GL (Fin 2) (Ql p)} {R : Rep 2 (Ol p)} {Y : GL (Fin 2) (Ql p)}
    (hY : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val) (γ : Γ F) :
    (gen R (Tm M γ)⁻¹).val.trace = (ρ γ).val.trace := by
  rw [hY _ (inv_mem (galoisTransport_mem M γ)), Matrix.trace_units_conj, Matrix.trace_transpose, ← map_inv (Tm M), e_T M, map_inv, inv_inv]
end TotallyRealModularity.Se
namespace TotallyRealModularity
open Se
theorem fontaineMazurOrdImplication_holds : FontaineMazurOrdImplication := by
  intro ob fm sh po ft mx lat
  obtain ⟨C1, h1⟩ := ob
  obtain ⟨C2, h2⟩ := fm
  refine ⟨max (max C1 C2) 5, fun F _ _ _ p _ ρ r ι hC sp cont unr dt lg tr ord => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have c1 : C1 < p := by omega
  have c2 : C2 < p := by omega
  have p5 : 5 ≤ p := by omega
  have spC := splitsCompletely_of_splits M sp
  have hdet : ∀ g ∈ Gal k, (ρ (e g)).val.det = eps p g := fun g hg => by
    rw [dt, eps]
    exact congrArg (fun x : ℤ_[p]ˣ => algebraMap ℚ_[p] (PadicAlgCl p) ((x : ℤ_[p]) : ℚ_[p])) (cyc_e M p hg)
  have q1 : IsHom (Gal k) (fun g => ρ (e g)) := hom_of M ρ
  have q2 : ContinuousOn (fun g => (ρ (e g)).val) (Gal k) :=
    (Units.continuous_val.comp cont).comp_continuousOn (e_cont M)
  have q3 := fz_of M r lg.1
  have q4 := full_of M lg.2
  have q5 : ∀ g ∈ Gal k, ‖(ρ (e g)).val.trace - ((r (e g)).val.trace.val : Ql p)‖ < 1 := fun g _ => tr (e g)
  obtain ⟨res, R, Y, rep, dual, hY, od⟩ := lat p k (fun g => ρ (e g)) (fun g => r (e g)) p5 fd q1 q2 q3 q4 hdet q5
  have od' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsOrdinaryDistinguished k P (fun g => r (e g)) := fun P hP hp => by
    obtain ⟨X, a, b, c⟩ := ord_tr M ord hP hp
    obtain ⟨g, hg, c⟩ := c
    exact od P X a b ⟨g, hg, c⟩ hP hp ((TotallyRealModularity.Pg.unramIn_of_SplC spC) P hP hp)
  have hY' : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val := hY
  have dd : ∀ g ∈ Gal k, eps p g * (gen R g).val.det = 1 := fun g hg =>
    det_dual (ρ := fun g => ρ (e g)) (hdet g hg) (hY' g hg)
  have t1 := fin_of M unr hY'
  have t2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k P R := fun P hP hp =>
    h1 p k P R c1 fd hP hp (spC P hP hp) (rep_loc rep) (fun g hg => dd g hg.2) (tri_dual M ord hP hp hY')
  have tg : CrystallineLiftDatum k R (fun g => r (e g)) := ⟨rep, t1, dd, t2, res, dual⟩
  obtain ⟨π, w2, B, hB⟩ := h2 p k ι R _ ⟨fd, inferInstance⟩ c2 (TotallyRealModularity.Pg.unramIn_of_SplC spC) tg
    (po sh p k _ (by omega) fd spC res od')
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  refine ⟨φ, hφ, (eig_of M hF hB).mono fun v ⟨c, hc, hΦ⟩ Φ => ?_⟩
  rw [← tr_gen M hY, ← hΦ Φ]
  exact hc
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.Sm
open Se
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}

theorem prime_to {π : Cusp k (Fin 2)} {φ : GT.G F → ℂ} {p : ℕ}
    (hF : ∀ (v : Pl F) (u : Pl k), (∀ x, x ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal) →
      (π.loc u).Sph → IsSphericalHeckeEigenvector φ v ((√(q u) : ℝ) * (RamanujanSelberg.satR π u).sum))
    (hs : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PolarisedDeformation.Sph π P) : PrimeTo p φ := by
  intro v hv
  let f : 𝓞 F ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv σ.symm
  set u : Pl k := ArtinSatoTate.Tr.plE f v with hu0
  have rel : ∀ x, x ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal := fun x => Iff.rfl
  have ov : (WeilDeligneTheory.ptV k u).P.under (𝓞 k) = u.asIdeal := (WeilDeligneTheory.ptV k u).ov
  have hpu : (p : 𝓞 k) ∈ u.asIdeal := (rel _).2 (by rwa [map_natCast])
  have hpP : (p : Zb) ∈ (WeilDeligneTheory.ptV k u).P := by
    rw [← ov, Ideal.under_def, Ideal.mem_comap, map_natCast] at hpu
    exact hpu
  obtain ⟨hP, h⟩ := hs _ (WeilDeligneTheory.ptV k u).max hpP
  rw [HilbertGaloisRepresentation.ContragredientRepresentation.pt_v (L := k) _ hP ov] at h
  exact ⟨_, hF v u rel h⟩
end TotallyRealModularity.Sm
namespace TotallyRealModularity
open Se Sm
theorem fontaineMazurOrdLatticeImplication_holds : FontaineMazurOrdLatticeImplication := by
  intro ob fm sl sh po ft mx lat
  obtain ⟨C1, h1⟩ := ob
  obtain ⟨C2, h2⟩ := fm
  obtain ⟨C3, h3⟩ := sl
  refine ⟨max (max (max C1 C2) C3) 5, fun F _ _ _ p _ ρ r ι hC sp cont unr dt lg tr ord => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have c1 : C1 < p := by omega
  have c2 : C2 < p := by omega
  have c3 : C3 < p := by omega
  have p5 : 5 ≤ p := by omega
  have spC := splitsCompletely_of_splits M sp
  have hdet : ∀ g ∈ Gal k, (ρ (e g)).val.det = eps p g := fun g hg => by
    rw [dt, eps]
    exact congrArg (fun x : ℤ_[p]ˣ => algebraMap ℚ_[p] (PadicAlgCl p) ((x : ℤ_[p]) : ℚ_[p])) (cyc_e M p hg)
  have q1 : IsHom (Gal k) (fun g => ρ (e g)) := hom_of M ρ
  have q2 : ContinuousOn (fun g => (ρ (e g)).val) (Gal k) :=
    (Units.continuous_val.comp cont).comp_continuousOn (e_cont M)
  have q3 := fz_of M r lg.1
  have q4 := full_of M lg.2
  have q5 : ∀ g ∈ Gal k, ‖(ρ (e g)).val.trace - ((r (e g)).val.trace.val : Ql p)‖ < 1 := fun g _ => tr (e g)
  obtain ⟨res, R, Y, rep, dual, hY, od⟩ := lat p k (fun g => ρ (e g)) (fun g => r (e g)) p5 fd q1 q2 q3 q4 hdet q5
  have od' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsOrdinaryDistinguished k P (fun g => r (e g)) := fun P hP hp => by
    obtain ⟨X, a, b, c⟩ := ord_tr M ord hP hp
    obtain ⟨g, hg, c⟩ := c
    exact od P X a b ⟨g, hg, c⟩ hP hp ((TotallyRealModularity.Pg.unramIn_of_SplC spC) P hP hp)
  have hY' : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val := hY
  have dd : ∀ g ∈ Gal k, eps p g * (gen R g).val.det = 1 := fun g hg =>
    det_dual (ρ := fun g => ρ (e g)) (hdet g hg) (hY' g hg)
  have t1 := fin_of M unr hY'
  have t2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k P R := fun P hP hp =>
    h1 p k P R c1 fd hP hp (spC P hP hp) (rep_loc rep) (fun g hg => dd g hg.2) (tri_dual M ord hP hp hY')
  have tg : CrystallineLiftDatum k R (fun g => r (e g)) := ⟨rep, t1, dd, t2, res, dual⟩
  have pp := po sh p k _ (by omega) fd spC res od'
  obtain ⟨π, w2, B, hB⟩ := h2 p k ι R _ ⟨fd, inferInstance⟩ c2 (TotallyRealModularity.Pg.unramIn_of_SplC spC) tg pp
  have hs := h3 p k ι R _ π ⟨fd, inferInstance⟩ c3 (TotallyRealModularity.Pg.unramIn_of_SplC spC) tg pp w2 ⟨B, hB⟩
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  refine ⟨φ, hφ, prime_to hF hs, (eig_of M hF hB).mono fun v ⟨c, hc, hΦ⟩ Φ => ?_⟩
  rw [← tr_gen M hY, ← hΦ Φ]
  exact hc
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
open EllipticTateModule (IsValuationRingOf)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.SerreFontaineMazurTraces
open Se Sm
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F} {p : ℕ} [Fact p.Prime]

theorem v1 {O : ValuationSubring Qb} {P : Ideal Zb} (h : IsValuationRingOf O P) {b : Zb} (hb : b ∉ P) : O.valuation (b : Qb) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (h b).1) (not_lt.1 fun c => hb ((h b).2.2 c))

theorem inert_e (M : NumberFieldGaloisModel F k σ τ e) {P : Ideal Zb} {g : G} (hk : g ∈ Gal k) (hg : g ∈ Ine P) : Inert (PulledBackClosureIdeal τ P) (e g) :=
  smul_sub_mem_of_galoisTransport_mem_inertia M _ P (by rw [T_e M hk]; exact hg)

theorem OE_symm_smul_eq_smul (M : NumberFieldGaloisModel F k σ τ e) {g : G} (hk : g ∈ Gal k) (x : 𝓞 (AlgebraicClosure F)) :
    HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm (e g • x) = g • HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm x := by
  rw [integerMap_smul_eq_galoisTransport_smul M, T_e M hk]

theorem isPeuRamifieeOnInertia_comp_of_det_eq_eb (M : NumberFieldGaloisModel F k σ τ e) {r : Γ F →* GL (Fin 2) (ZMod p)} {P : Ideal Zb}
    (hd : ∀ g ∈ Gal k, (r (e g)).val.det = eb p g) (hI : Ine P ≤ Gal k) (h : IsPeuRamifieeOnInertia r (PulledBackClosureIdeal τ P)) :
    IsPeuRamifieeOnInertia₂ P (fun g => r (e g)) := by
  obtain ⟨X, ζ, y, hζ, hy, H⟩ := h
  have hz : IsPrimitiveRoot (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm ζ) p := hζ.map_of_injective (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm).injective
  refine ⟨X, (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm ζ : Zb), (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm y : Zb),
    hz.map_of_injective (f := algebraMap Zb Qb) RingOfIntegers.coe_injective, fun O hO => v1 hO hy, fun g hg => ?_⟩
  obtain ⟨κ, h1, h2⟩ := H _ (inert_e M (hI hg) hg)
  refine ⟨κ, ?_, ?_⟩
  · have := congrArg (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm) h1
    rw [OE_symm_smul_eq_smul M (hI hg), map_mul, map_pow] at this
    exact congrArg (algebraMap Zb Qb) this
  · rw [h2, hd g (hI hg)]

theorem hasLevelTwoFundamentalTrace_galoisModel (M : NumberFieldGaloisModel F k σ τ e) {r : Γ F →* GL (Fin 2) (ZMod p)} {P : Ideal Zb} (hI : Ine P ≤ Gal k)
    (h : HasLevelTwoFundamentalCharacters r (PulledBackClosureIdeal τ P)) : HasLevelTwoFundamentalTrace (Ine P) P (fun g => r (e g)) := by
  obtain ⟨π, hπ, H⟩ := h
  have pp : p.Prime := Fact.out
  have n0 : 0 < p ^ 2 - 1 := by
    have := Nat.pow_lt_pow_left pp.one_lt (two_ne_zero)
    omega
  set t : Zb := HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm π with ht
  have h1 : t ^ (p ^ 2 - 1) = p := by rw [ht, ← map_pow, hπ, map_natCast]
  have h2 : (t : Qb) ^ (p ^ 2 - 1) = p := congrArg (algebraMap Zb Qb) h1 |>.trans (map_natCast _ _)
  have p0 : (p : Qb) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  have t0 : (t : Qb) ≠ 0 := fun c => p0 (by rw [← h2, c, zero_pow n0.ne'])
  refine ⟨t, h2, fun g hg O hO => ?_⟩
  have hw : ((g (t : Qb)) / t) ^ (p ^ 2 - 1) = 1 := by
    rw [div_pow, ← map_pow, h2, map_natCast, div_self p0]
  have hint : IsIntegral ℤ (g (t : Qb) / t) :=
    IsIntegral.of_pow n0 (by rw [hw]; exact isIntegral_one)
  obtain ⟨ω, hω⟩ : ∃ ω : Zb, (ω : Qb) = g (t : Qb) / t := ⟨⟨_, hint⟩, rfl⟩
  have e1 : e g • π = (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm).symm ω * π := by
    apply (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm).injective
    rw [OE_symm_smul_eq_smul M (hI hg), map_mul, RingEquiv.apply_symm_apply, ← ht]
    apply RingOfIntegers.coe_injective
    show g (t : Qb) = (ω : Qb) * t
    rw [hω, div_mul_cancel₀ _ t0]
  have e2 := H _ (inert_e M (hI hg) hg) _ e1
  rw [Ideal.mem_comap, map_sub, map_natCast, map_add, map_pow, RingEquiv.apply_symm_apply] at e2
  have e3 := (hO _).2.1 e2
  rw [← hω]
  exact e3

theorem isFlatOnInertia_galoisModel (M : NumberFieldGaloisModel F k σ τ e) {r : Γ F →* GL (Fin 2) (ZMod p)} {P : Ideal Zb}
    (hd : ∀ g ∈ Gal k, (r (e g)).val.det = eb p g) (hI : Ine P ≤ Gal k)
    (h : IsPeuRamifieeOnInertia r (PulledBackClosureIdeal τ P) ∨ HasLevelTwoFundamentalCharacters r (PulledBackClosureIdeal τ P)) : IsFlatOnInertia P (fun g => r (e g)) :=
  h.imp (isPeuRamifieeOnInertia_comp_of_det_eq_eb M hd hI) (hasLevelTwoFundamentalTrace_galoisModel M hI)
end TotallyRealModularity.SerreFontaineMazurTraces
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.OpenLevelForms
open Se
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

theorem frob_ex (M : NumberFieldGaloisModel F k σ τ e) {P : Ideal Zb} (hP : P.IsMaximal) {φ : G} (hφ : IsFrob k P φ) {u : Pl k}
    (hu : P.under (𝓞 k) = u.asIdeal) : ∃ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u),
      (Φ.σ : Γ F) = e φ := by
  have hN : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = Ideal.absNorm (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u).asIdeal :=
    (HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ P hu).trans (ArtinSatoTate.Tr.absNorm_comap (RingOfIntegers.mapRingEquiv σ) u.asIdeal).symm
  have h0 : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ≠ 0 := by
    have hq : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = Ideal.absNorm u.asIdeal := HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ P hu
    rw [hq]
    exact fun h => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have st : φ ∈ Dec P := ArtinSatoTate.UnramifiedEulerFactors.stab_of hP.isPrime h0 hφ.2
  have := hP.isPrime
  refine ⟨⟨PulledBackClosureIdeal τ P, Ideal.comap_isPrime _ _, pulledBackClosureIdeal_liesOver M hu, ⟨e φ, (dec_iff M _ P).2 (by rw [T_e M hφ.1]; exact st)⟩,
    fun x => ?_⟩, rfl⟩
  rw [← hN, Ideal.mem_comap, map_sub, map_pow]
  show HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm (e φ • x) - _ ∈ P
  rw [integerMap_smul_eq_galoisTransport_smul M, T_e M hφ.1]
  exact hφ.2 _

end TotallyRealModularity.OpenLevelForms
end
end
