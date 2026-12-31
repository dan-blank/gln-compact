import Functoriality.SmallRank.GaloisRepresentations.RankOne.Families
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
import Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
section
open NumberField Matrix
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime]
def twistByAbsTriangularPower (π : FC n) (ω : Hecke π.k) : Hecke π.k := ω.mul (Hecke.abs π.k ((-(∑ i : Fin n, (i : ℤ)) : ℤ) : ℂ))
end LocalCoefficients
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Det
variable {n l : ℕ} [Fact l.Prime]
theorem zpow_sum' {E I : Type} [Field E] [Fintype I] {x : E} (h : x ≠ 0) (a : I → ℤ) : ∏ i, x ^ a i = x ^ ∑ i, a i := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ h]
variable {ι : Ql l ≃+* ℂ} {π : FC n} {ρ : Rep n (Ol l)} {ω : Hecke π.k}
theorem alg_twistByAbsTriangularPower {a} (w : π.π.Wt a) (c : π.π.IsCC ω) : Alg (twistByAbsTriangularPower π ω) fun τ => ∑ i, a τ i + ∑ i : Fin n, (i : ℤ) := by
  simpa [twistByAbsTriangularPower] using alg_mul (alg_cc w c) (Gal.alg_norm π.k (-(∑ i : Fin n, (i : ℤ))))
section
open PadicHodge PadicHodge.W PadicHodge.G
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {R : LRep p n} {T : LRep p 1}
theorem HB_det_of_HB {δ a} (ho : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, (T g).val 0 0 = (R g).val.det) (h : HasWeightEigenbasis₂ R δ a) :
    HasWeightEigenbasis₂ T δ fun _ => ∑ i, a i := by
  obtain ⟨U, A, hU, h⟩ := h
  refine ⟨H ⊓ U, GeneralLinearGroup.scalar _ (GeneralLinearGroup.det A), ho.inter hU, fun g hg => ?_⟩
  have := congrArg Matrix.det (h g hg.2)
  rw [det_mul, det_mul, det_diagonal, zpow_sum' (cyclotomicCharacter_padicComplex_ne_zero g)] at this
  erw [← RingHom.map_det, ← RingHom.map_det] at this
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [Matrix.mul_apply, e g hg.1, GeneralLinearGroup.scalar] using this
theorem ht_det {δ M} (t : IsRepL H T) (e : ∀ g ∈ H, (T g).val 0 0 = (R g).val.det) (d : IsHodgeTateLocal H R) (h : HasHT H R δ M) :
    HasHT H T δ {M.sum} := by
  obtain ⟨a, rfl, b⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal d h
  simpa [Finset.sum_eq_multiset_sum] using (HB_det_of_HB t.1 e b).has t
end
end LocalCoefficients.Det
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Det
open AutomorphicRepresentationsGL.GaloisRepresentationBasics SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.ZelevinskyClassification
variable {n l : ℕ} [Fact l.Prime]
section
variable {x : Pt}
def HasDetAbsExponent (x : Pt) (θ : G → ℂ) (u : ℝ) : Prop := ∃ d, HasDeterminantCharacter₂ x θ d ∧ ∀ w : x.W, ‖d w‖ = (x.q : ℝ) ^ (deg x.k x.P w * u)
theorem qpos (x : Pt) : (0 : ℝ) < x.q := by have := (weil.phi x).2.2.1; positivity
theorem HasDetAbsExponent.add {θ θ' u u'} (h : HasDetAbsExponent x θ u) (h' : HasDetAbsExponent x θ' u') : HasDetAbsExponent x (θ + θ') (u + u') := by
  obtain ⟨d, a, b⟩ := h
  obtain ⟨d', a', b'⟩ := h'
  refine ⟨d * d', fun w => ?_, fun w => by rw [Pi.mul_apply, norm_mul, b, b', mul_add, Real.rpow_add (qpos x)]⟩
  obtain ⟨M, c, e⟩ := a w
  obtain ⟨M', c', e'⟩ := a' w
  exact ⟨M + M', fun k => by simp [c, c'], by simp [e, e']⟩
theorem HasDetAbsExponent.zero : HasDetAbsExponent x 0 0 := ⟨1, fun _ => ⟨0, by simp, by simp⟩, by simp⟩
theorem dn_irr (a : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ m : ℕ, a.1 1 = m ∧ ∀ s : ℝ, HasDetAbsExponent x (a.1 * nrm x.k x.P s) (m * s) := by
  obtain ⟨m, τ, -, -, b, e⟩ := a.2
  refine ⟨m, by rw [e, ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]; exact (congrArg trace τ.map_one).trans (by simp), fun s => ?_⟩
  let ρ : x.W →* Mat m ℂ := MonoidHom.mk ⟨fun w => weilNormHom weil x s w • τ w, by simp⟩ fun a b => by
    simp [smul_smul, mul_comm]
  refine ⟨fun w => (ρ w).det, (show ch ρ = a.1 * nrm x.k x.P s from funext fun g => ?_) ▸ ZelevinskyClassification.dt_character_det ρ, fun w => ?_⟩
  · rw [e]
    simp only [ch, subgroupExtendByZero₃, Pi.mul_apply]
    split_ifs with m
    · show (nrm x.k x.P s g • τ ⟨g, m⟩).trace = _
      rw [trace_smul, smul_eq_mul, mul_comm]
    · simp
  · show ‖(nrm x.k x.P s w • τ w).det‖ = _
    rw [det_smul, norm_mul, norm_pow, Ld.det_bdd b, norm_nrm weil, mul_one, ← Real.rpow_mul_natCast (qpos x).le]
    congr 1; simp; ring
theorem dn_par (φ : Par x) : HasDetAbsExponent x (chP x φ) (φ.map fun a => ((locOf x).dim a.1 : ℝ) * a.2).sum := by
  induction φ using Multiset.induction_on with
  | empty => exact HasDetAbsExponent.zero
  | cons a φ ih =>
    rw [chP, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    refine HasDetAbsExponent.add ?_ ih
    obtain ⟨m, e, h⟩ := dn_irr a.1.1
    have : ∀ J : ℕ, HasDetAbsExponent x (a.1.1.1 * ∑ i ∈ Finset.range J, nrm x.k x.P (a.2 + (a.1.2 : ℂ) / 2 - i))
        (m * (J * (a.2 + (a.1.2 : ℝ) / 2) - J * (J - 1) / 2)) := fun J => by
      induction J with
      | zero => simpa using HasDetAbsExponent.zero
      | succ J ih =>
        rw [Finset.sum_range_succ, mul_add]
        convert ih.add (h (a.2 + (a.1.2 : ℝ) / 2 - J)) using 1
        · push_cast; rfl
        · push_cast; ring
    convert this (a.1.2 + 1) using 1
    · rfl
    have : (locOf x).dim a.1 = m * (a.1.2 + 1) := by
      show ⌊(a.1.1.1 1).re⌋₊ * _ = _
      rw [e]; simp
    rw [this]; push_cast; ring
theorem norm_det (V : WeilDeligneRep₂ x.k x.P ℂ n) (w : x.W) :
    ‖(V.ρ w).det‖ = (x.q : ℝ) ^ (deg x.k x.P w * (V.par.map fun a => ((locOf x).dim a.1 : ℝ) * a.2).sum) := by
  obtain ⟨d, a, b⟩ := dn_par (x := x) V.par
  rw [LocalCoefficients.wlf.par.chP] at a
  exact (congrArg (‖·‖) (congrFun (a.uniq (ZelevinskyClassification.dt_character_det V.ρ)) w).symm).trans (b w)
theorem ex_wd (φ : Par x) (h : parameterDim φ = n) : ∃ V : WeilDeligneRep₂ x.k x.P ℂ n, V.par = φ := by
  subst h
  exact (LocalCoefficients.wlf.par.surj x φ).imp fun _ h => h.2
end
theorem dimP_parT (S : SupercuspidalCorrespondenceExists) (π : FC n) (P hP) : parameterDim (π.normalizedTwistParameter P hP) = n :=
  (((LocalCoefficients.recs S).1 (π.pt P hP)).dim _ _ ((LocalCoefficients.locF_holds _ n π.π (π.pt P hP).v).2.2.2.2.1 _).1).trans (Fintype.card_fin n)
end LocalCoefficients.Det
end
end
