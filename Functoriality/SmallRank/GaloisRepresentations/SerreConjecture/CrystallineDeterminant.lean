import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.KummerClasses
import Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicHodge PH
noncomputable section
namespace TotallyRealModularity.H.i
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open PadicHodge.Z PadicHodge.G PadicHodge.W PadicHodge.TriangularMinors Polynomial Matrix in
theorem crystalline_weight_zero_unramified {H : Subgroup (PadicHodge.Γ p)} {ρ : LRep p 1} (hc : Crys H ρ) (hT : ∀ γ, HasHT H ρ γ {0}) {g : PadicHodge.Γ p} (hH : g ∈ H)
    (hg : Deg g 0 0) : (ρ g).val 0 0 = 1 := by
  obtain ⟨W, h6⟩ := IsAdmissibleOver.map (σ := fun g => algClosureTensorMap (σB g)) (σ' := fun g => algClosureTensorMap (σT _ g)) (coeffTensorMap _ (βT ℤ_[p]))
    (fun g => cmap_tmap_eq_tmap_cmap (βT_σ g)) hc.2
  have h1 : ∀ g ∈ H, acT σX ρ g (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W).val =
      (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W).val := fun g hg => by
    have := congrArg (·.map C) (h6 g hg)
    simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, ← σX_C] at this
    exact this
  obtain ⟨χ, X, a, b⟩ := ord_core (n := 0) hc.1 hc.1.1 le_rfl (by simpa using hT)
    (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W) h1 (fun g hg _ => h1 g hg)
    (Matrix.ext fun i j => by
      fin_cases i; fin_cases j
      simp [NilpotentJordanBlock, Matrix.mul_apply])
  have e := (b g hH).2 0
  rw [a g hH hg] at e
  rw [← TotallyRealModularity.FontaineLaffaille.o.cj1 X, e]; simp
section
variable {l : ℕ} [Fact l.Prime]
def conjEmbedding (γ : PadicHodge.Γ l) (j : Qb →+* Ql l) : Qb →+* Ql l := (γ : Ql l →+* Ql l).comp j
theorem induces_conjEmbedding {j : Qb →+* Ql l} {P : Ideal Zb} (γ : PadicHodge.Γ l) (h : Ind j P) : Ind (conjEmbedding γ j) P := fun x => by
  rw [h x]; simp [conjEmbedding, norm_gal]
theorem res_conjEmbedding (j : Qb →+* Ql l) (γ g : PadicHodge.Γ l) : res (conjEmbedding γ j) g = res j (γ⁻¹ * g * γ) := by
  ext x
  apply j.injective
  apply γ.injective
  have := res_spec (conjEmbedding γ j) g x
  simp only [conjEmbedding, RingHom.comp_apply] at this
  simp only [RingHom.coe_coe] at this
  refine this.trans ?_
  rw [res_spec]
  simp [AlgEquiv.mul_apply]
theorem ht_at {n : ℕ} {j : Qb →+* Ql l} {k : Fld} {P : Ideal Zb} {σ : Rep n (Ol l)} {γ : PadicHodge.Γ l}
    (o : IsOpen (localGaloisComap (l := l) (conjEmbedding γ j) k P : Set (PadicHodge.Γ l))) {M} (d : IsHodgeTateLocal (localGaloisComap j k P) (localPullbackRep j σ)) (h : HasHT (localGaloisComap (conjEmbedding γ j) k P) (localPullbackRep (conjEmbedding γ j) σ) 1 M) :
    HasHT (localGaloisComap j k P) (localPullbackRep j σ) γ M := by
  have := ((local_admissibility_laws l).res n (localGaloisComap j k P) (localGaloisComap (conjEmbedding γ j) k P) (localPullbackRep j σ) (localPullbackRep (conjEmbedding γ j) σ) 1 γ o (fun g hg => by
    simpa [localGaloisComap, res_conjEmbedding] using hg) (fun g _ => by simp [localPullbackRep, res_conjEmbedding])).2.2.2.1 d
  simpa using (this.2 1 M).2 h
end
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicHodge PH WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A LocalCoefficients.Gal
noncomputable section
namespace TotallyRealModularity.H.i
structure IsIndexTwoWithRep (D B : Subgroup G) (s : G) : Prop where
  mem : s ∈ D
  ne : s ∉ B
  memOrInvMulMem : ∀ g ∈ D, g ∈ B ∨ s⁻¹ * g ∈ B
theorem IsIndexTwoWithRep.of {D B : Subgroup G} {s : G} (h : IsIndexTwoWithRep D B s) {g : G} (hg : g ∈ D) (n : g ∉ B) : s⁻¹ * g ∈ B :=
  (h.memOrInvMulMem g hg).resolve_left n
theorem IsIndexTwoWithRep.two {D B : Subgroup G} {s : G} (h : IsIndexTwoWithRep D B s) {x y : G} (hx : x ∈ D) (hy : y ∈ D) (nx : x ∉ B) (ny : y ∉ B) :
    x * y ∈ B := by
  have b1 := h.of hx nx
  have b2 := h.of hy ny
  have m : x * s ∈ D := mul_mem hx h.mem
  have g : x * s ∈ B := by
    by_contra c
    have := h.of m c
    exact h.ne (by simpa [mul_assoc] using mul_mem (inv_mem b1) this)
  simpa [mul_assoc] using mul_mem g b2
theorem IsIndexTwoWithRep.conj {D B : Subgroup G} {s : G} (h : IsIndexTwoWithRep D B s) {b : G} (hD : b ∈ D) (hB : b ∈ B) : s⁻¹ * b * s ∈ B := by
  by_contra c
  have m : s⁻¹ * b * s ∈ D := mul_mem (mul_mem (inv_mem h.mem) hD) h.mem
  have := h.two h.mem m h.ne c
  exact h.ne (by simpa [mul_assoc] using mul_mem (inv_mem hB) this)
variable {l : ℕ} [Fact l.Prime]
def rk (k : Type) [Field k] [Algebra k Qb] (j : Qb →+* Ql l) : k →+* Ql l := j.comp (algebraMap k Qb)
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing LocalLiftingRing.B PadicHodge PH
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
theorem not_scal {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)} (fF : FiniteDimensional ℚ F) (hP : P.IsMaximal)
    (hfz : EllipticTateModule.IsOpenKernelHom (loc F P) ρb) (hI : Irr (loc F P) ρb) {t : GL (Fin 2) (kl l)} (c : kl l) (hc : t.val = c • 1)
    (hgen : ∀ τ ∈ Ine P ⊓ Gal F, ∃ i : ℕ, ρb τ = t ^ i) : False := by
  obtain ⟨hom, N, fN, hN⟩ := hfz
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField F fF
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have φl := LocalLiftingRing.frob_loc fF hP hφ
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (ρb φ).val)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have e1 : (ρb φ).val *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
  refine no_line hI hv.2 fun g hg => ?_
  obtain ⟨a, σ, u, hσ, hu, hu', rfl⟩ := (LocalLiftingRing.unr F P φ fF hP hφ).1 N fN g hg
  have σl : σ ∈ loc F P := ⟨Ine_le_Dec P hσ.1, hσ.2⟩
  obtain ⟨i, hi⟩ := hgen σ hσ
  have pv : ∀ n : ℕ, ((ρb φ) ^ n).val *ᵥ v = μ ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, e1, smul_smul, pow_succ]
  refine ⟨μ ^ a * c ^ i, ?_⟩
  rw [hom _ (mul_mem σl (pow_mem φl a)) _ hu, hom _ σl _ (pow_mem φl a), hN u ⟨hu, hu'⟩, mul_one, hom.pow φl, hi,
    Units.val_mul, ← Matrix.mulVec_mulVec, pv, Units.val_pow_eq_pow_val, hc, Matrix.mulVec_smul, smul_pow, one_pow,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
theorem mono {a b a' b' : kl l} (hab : a ≠ b) {m : GL (Fin 2) (kl l)}
    (h : m.val * !![a, 0; 0, b] = !![a', 0; 0, b'] * m.val) :
    (m.val 0 1 = 0 ∧ m.val 1 0 = 0) ∨ (m.val 0 0 = 0 ∧ m.val 1 1 = 0) := by
  have d : m.val 0 0 * m.val 1 1 - m.val 0 1 * m.val 1 0 ≠ 0 := by
    have := m.det_ne_zero
    rwa [Matrix.det_fin_two] at this
  have e := fun i j => congrFun (congrFun h i) j
  have h00 : m.val 0 0 * a = a' * m.val 0 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 0
  have h01 : m.val 0 1 * b = a' * m.val 0 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 1
  have h10 : m.val 1 0 * a = b' * m.val 1 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 0
  have h11 : m.val 1 1 * b = b' * m.val 1 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 1
  by_cases c : m.val 0 1 = 0
  · left
    refine ⟨c, ?_⟩
    rw [c, zero_mul, sub_zero] at d
    have n0 := left_ne_zero_of_mul d
    have n1 := right_ne_zero_of_mul d
    have e1 : b' = b := by
      have : m.val 1 1 * (b - b') = 0 := by linear_combination h11
      have := (mul_eq_zero.1 this).resolve_left n1
      linear_combination -this
    have : m.val 1 0 * (a - b) = 0 := by rw [e1] at h10; linear_combination h10
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab)
  · right
    have e1 : a' = b := by
      have : m.val 0 1 * (b - a') = 0 := by linear_combination h01
      have := (mul_eq_zero.1 this).resolve_left c
      linear_combination -this
    have n0 : m.val 0 0 = 0 := by
      have : m.val 0 0 * (a - b) = 0 := by rw [e1] at h00; linear_combination h00
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab)
    refine ⟨n0, ?_⟩
    rw [n0, zero_mul, zero_sub, neg_ne_zero] at d
    have n1 := right_ne_zero_of_mul d
    have e2 : b' = a := by
      have : m.val 1 0 * (a - b') = 0 := by linear_combination h10
      have := (mul_eq_zero.1 this).resolve_left n1
      linear_combination -this
    have : m.val 1 1 * (b - a) = 0 := by rw [e2] at h11; linear_combination h11
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab.symm)
theorem shape {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)} (fF : FiniteDimensional ℚ F) (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (hfz : EllipticTateModule.IsOpenKernelHom (loc F P) ρb) (hI : Irr (loc F P) ρb) :
    ∃ (k₂ : Fld) (s : G) (Y : GL (Fin 2) (kl l)), F ≤ k₂ ∧ FiniteDimensional ℚ k₂ ∧ IsIndexTwoWithRep (loc F P) (Gal k₂) s ∧
      (∀ g ∈ loc F P, (g ∈ Gal k₂ → (cj Y ρb g).val 0 1 = 0 ∧ (cj Y ρb g).val 1 0 = 0) ∧
        (g ∉ Gal k₂ → (cj Y ρb g).val 0 0 = 0 ∧ (cj Y ρb g).val 1 1 = 0)) ∧ (cj Y ρb s).val 1 0 = 1 := by
  have hom := hfz.1
  obtain ⟨N, fN, hN⟩ := hfz.2
  obtain ⟨s₁, e, ms, he, hse, hgen⟩ := kill hP hl hfz hI
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  have sl : s₁ ∈ loc F P := ⟨Ine_le_Dec P ms.1, ms.2⟩
  have e0 : (e : kl l) ≠ 0 := fun h => by
    have hp : l.Prime := Fact.out
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 he.symm ((CharP.cast_eq_zero_iff (kl l) l e).1 h)
  have ns : ∀ c : kl l, (ρb s₁).val ≠ c • 1 := fun c hc => not_scal fF hP hfz hI c hc hgen
  obtain ⟨Y, a, b, hab, hY⟩ := diag_of e0 hse ns
  have hM : ∀ x ∈ loc F P, ∀ y ∈ loc F P, cj Y ρb (x * y) = cj Y ρb x * cj Y ρb y := fun x hx y hy => by
    simp only [cj, hom x hx y hy]; group
  have key : ∀ g ∈ loc F P, ((cj Y ρb g).val 0 1 = 0 ∧ (cj Y ρb g).val 1 0 = 0) ∨
      ((cj Y ρb g).val 0 0 = 0 ∧ (cj Y ρb g).val 1 1 = 0) := fun g hg => by
    have tI : g * s₁ * g⁻¹ ∈ Ine P ⊓ Gal F :=
      ⟨conj_mem_inertia₅ hg.1 ms.1, (Gal F).mul_mem ((Gal F).mul_mem hg.2 ms.2) ((Gal F).inv_mem hg.2)⟩
    have tl : g * s₁ * g⁻¹ ∈ loc F P := ⟨Ine_le_Dec P tI.1, tI.2⟩
    obtain ⟨i, hi⟩ := hgen _ tI
    have c1 : cj Y ρb g * cj Y ρb s₁ = cj Y ρb (g * s₁ * g⁻¹) * cj Y ρb g := by
      rw [← hM g hg s₁ sl, ← hM _ tl g hg]; congr 1; group
    have c2 : cj Y ρb (g * s₁ * g⁻¹) = (cj Y ρb s₁) ^ i := by simp only [cj, hi, conj_pow]
    have dv : ∀ i : ℕ, ((cj Y ρb s₁) ^ i).val = !![a ^ i, 0; 0, b ^ i] := fun i => by
      induction i with
      | zero => simp [Matrix.one_fin_two]
      | succ i ih =>
        rw [pow_succ, Units.val_mul, ih]
        change _ * (Y * ρb s₁ * Y⁻¹).val = _
        rw [hY]
        simp [pow_succ]
    refine mono hab (a' := a ^ i) (b' := b ^ i) ?_
    have := congrArg Units.val c1
    rw [Units.val_mul, Units.val_mul, c2, dv] at this
    rw [← this]
    congr 1
    exact hY.symm
  let B₂ : Subgroup G :=
    { carrier := {g | g ∈ loc F P ∧ (cj Y ρb g).val 0 1 = 0 ∧ (cj Y ρb g).val 1 0 = 0}
      one_mem' := ⟨one_mem _, by simp [cj, hom.one], by simp [cj, hom.one]⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [hM x hx.1 y hy.1, Units.val_mul, Matrix.mul_apply]
        simp [Fin.sum_univ_two, hx.2.1, hy.2.1], by
        rw [hM x hx.1 y hy.1, Units.val_mul, Matrix.mul_apply]
        simp [Fin.sum_univ_two, hx.2.2, hy.2.2]⟩
      inv_mem' := fun {x} hx => by
        have m := inv_mem hx.1
        have c : cj Y ρb x⁻¹ * cj Y ρb x = 1 := by
          rw [← hM _ m _ hx.1]; simp [cj, hom.one]
        have d : (cj Y ρb x).val 0 0 * (cj Y ρb x).val 1 1 ≠ 0 := by
          have := (cj Y ρb x).det_ne_zero
          rwa [Matrix.det_fin_two, hx.2.1, zero_mul, sub_zero] at this
        have c' := fun i j => congrArg (fun u : GL (Fin 2) (kl l) => u.val i j) c
        refine ⟨m, ?_, ?_⟩
        · have := c' 0 1
          simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hx.2.1] at this
          exact this.resolve_right (right_ne_zero_of_mul d)
        · have := c' 1 0
          simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hx.2.2] at this
          exact this.resolve_right (left_ne_zero_of_mul d) }
  obtain ⟨j, hj⟩ := (trans l).ex P hP hl
  have oU : IsOpen (B₂.comap (res j) : Set (PadicHodge.Γ l)) := by
    refine Subgroup.isOpen_mono (H₁ := localGaloisComap j F P ⊓ (Gal N).comap (res j)) (fun γ hγ => ⟨hγ.1, ?_⟩) ?_
    · have := hN _ ⟨hγ.1, hγ.2⟩
      simp [cj, this]
    · exact (LarsenPink.isOpen_localGaloisSubgroup hj F).inter ((isOpen_Gal N).preimage ((trans l).inj j).2.1)
  obtain ⟨k₂, le, fd, hk⟩ := (trans l).exact P j F hj fF (B₂.comap (res j)) (fun γ hγ => hγ.1) oU
  have mem : ∀ g ∈ loc F P, g ∈ Gal k₂ ↔ g ∈ B₂ := fun g hg => by
    obtain ⟨γ, rfl⟩ := LarsenPink.res_surj hP hj hg.1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : γ ∈ localGaloisComap j k₂ P := ⟨hg.1, h⟩
      rw [hk] at this
      exact this
    · have : γ ∈ B₂.comap (res j) := h
      rw [← hk] at this
      exact this.2
  obtain ⟨s, sD, sn⟩ : ∃ s ∈ loc F P, s ∉ Gal k₂ := by
    by_contra c
    push Not at c
    refine no_line hI (v := (Y⁻¹).val *ᵥ ![1, 0]) (fun e => ?_) fun g hg => ?_
    · have := congrArg (Y.val *ᵥ ·) e
      simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact one_ne_zero (congrFun this 0)
    · refine ⟨(cj Y ρb g).val 0 0, ?_⟩
      have d := (mem g hg).1 (c g hg)
      have e1 : (cj Y ρb g).val *ᵥ ![1, 0] = (cj Y ρb g).val 0 0 • ![1, 0] := by
        ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, d.2.2]
      rw [← Matrix.mulVec_smul, ← e1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      simp only [cj, ← Units.val_mul]
      congr 1
      group
  have dg : ∀ g ∈ loc F P, g ∈ Gal k₂ → (cj Y ρb g).val 0 1 = 0 ∧ (cj Y ρb g).val 1 0 = 0 := fun g hg h =>
    ((mem g hg).1 h).2
  have ad : ∀ g ∈ loc F P, g ∉ Gal k₂ → (cj Y ρb g).val 0 0 = 0 ∧ (cj Y ρb g).val 1 1 = 0 := fun g hg h =>
    (key g hg).resolve_left fun d => h ((mem g hg).2 ⟨hg, d⟩)
  have dich : ∀ g ∈ loc F P, g ∈ Gal k₂ ∨ s⁻¹ * g ∈ Gal k₂ := fun g hg => by
    by_contra c
    push Not at c
    have m := mul_mem (inv_mem sD) hg
    have a1 := ad s sD sn
    have a2 := ad _ m c.2
    have e : cj Y ρb g = cj Y ρb s * cj Y ρb (s⁻¹ * g) := by rw [← hM s sD _ m, mul_inv_cancel_left]
    refine c.1 ((mem g hg).2 ⟨hg, ?_, ?_⟩)
    · rw [e, Units.val_mul, Matrix.mul_apply]; simp [Fin.sum_univ_two, a1.1, a2.2]
    · rw [e, Units.val_mul, Matrix.mul_apply]; simp [Fin.sum_univ_two, a1.2, a2.1]
  have m0 : (cj Y ρb s).val 1 0 ≠ 0 := by
    have := (cj Y ρb s).det_ne_zero
    rw [Matrix.det_fin_two, (ad s sD sn).1, zero_mul, zero_sub, neg_ne_zero] at this
    exact right_ne_zero_of_mul this
  set c := ((cj Y ρb s).val 1 0)⁻¹ with hc
  have c0 : c ≠ 0 := inv_ne_zero m0
  let E : GL (Fin 2) (kl l) := ⟨!![1, 0; 0, c], !![1, 0; 0, c⁻¹], by simp [Matrix.one_fin_two, c0], by
    simp [Matrix.one_fin_two, c0]⟩
  have ce : ∀ g, (cj (E * Y) ρb g).val = !![(cj Y ρb g).val 0 0, (cj Y ρb g).val 0 1 * c⁻¹;
      c * (cj Y ρb g).val 1 0, (cj Y ρb g).val 1 1] := fun g => by
    have e1 : cj (E * Y) ρb g = E * cj Y ρb g * E⁻¹ := by simp only [cj]; group
    have e2 : (E⁻¹).val = !![1, 0; 0, c⁻¹] := rfl
    rw [e1, Units.val_mul, Units.val_mul, e2]
    change !![1, 0; 0, c] * _ * _ = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, c0, Matrix.vecMul, dotProduct]
    field_simp
  refine ⟨k₂, s, E * Y, le, fd, ⟨sD, sn, dich⟩, fun g hg => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · simp [ce, dg g hg h]
  · simp [ce, ad g hg h]
  · simp [ce, hc, m0]
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open EllipticTateModule.TeichmullerQuadraticTwisting (dg ad diag_mul_diag dg_mul_ad_eq_ad antidiag_mul_diag ad_ad)
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
end TotallyRealModularity.H.i
end
end
