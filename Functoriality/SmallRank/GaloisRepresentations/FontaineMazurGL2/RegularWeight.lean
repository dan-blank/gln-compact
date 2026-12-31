import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ExactBaseChange
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SelfDualTwist
import Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ConjugateSelfDualForm
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Main
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrescribedInfinityComponent
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.DescentFromCMFields
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.DataBelowTower
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightLemmas
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Main
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule EllipticTateModule.TeichmullerQuadraticTwisting EllipticTateModule.SolubleExtensionBadPlaces
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.RegularWeightMatrixLemmas
section mat
variable {K : Type} [Field K]

theorem J_entries (J : Matrix (Fin 2) (Fin 2) K) (h : J * J = -1) (hs : ∀ c : K, J ≠ c • 1) :
    J 1 1 = - J 0 0 ∧ J 0 0 ^ 2 + J 0 1 * J 1 0 = -1 := by
  have a := fun i j => congrFun (congrFun h i) j
  have a0 := a 0 0; have a1 := a 0 1; have a2 := a 1 0; have a3 := a 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a0 a1 a2 a3
  have e : J 0 0 + J 1 1 = 0 := by
    by_contra n
    have q : J 0 1 = 0 := (mul_eq_zero.1 (show (J 0 0 + J 1 1) * J 0 1 = 0 by linear_combination a1)).resolve_left n
    have s : J 1 0 = 0 := (mul_eq_zero.1 (show (J 0 0 + J 1 1) * J 1 0 = 0 by linear_combination a2)).resolve_left n
    have d : J 0 0 - J 1 1 = 0 := (mul_eq_zero.1 (show (J 0 0 + J 1 1) * (J 0 0 - J 1 1) = 0 by
      linear_combination a0 - a3)).resolve_left n
    refine hs (J 0 0) (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [q, s, (sub_eq_zero.1 d).symm]
  exact ⟨by linear_combination e, by linear_combination a0⟩

theorem disc_comm (two : (2 : K) ≠ 0) (J A : Matrix (Fin 2) (Fin 2) K) (h : J * J = -1) (hs : ∀ c : K, J ≠ c • 1)
    (hc : J * A = A * J) : A.trace ^ 2 ≠ 4 * A.det ∨ ∃ c : K, A = c • 1 := by
  obtain ⟨e, hJ⟩ := J_entries J h hs
  by_cases hD : A.trace ^ 2 = 4 * A.det
  swap
  · exact .inl hD
  refine .inr ⟨A 0 0, ?_⟩
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hD
  have k := fun i j => congrFun (congrFun hc i) j
  have k0 := k 0 0; have k1 := k 0 1; have k2 := k 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, e] at k0 k1 k2
  generalize J 0 0 = p at *
  generalize J 0 1 = q at *
  generalize J 1 0 = s at *
  generalize hx : A 0 0 - A 1 1 = x
  have hD' : x ^ 2 + 4 * A 0 1 * A 1 0 = 0 := by rw [← hx]; linear_combination hD
  have h1 : 2 * p * A 0 1 = q * x := by rw [← hx]; linear_combination k1
  have h2 : s * x - 2 * p * A 1 0 = 0 := by rw [← hx]; linear_combination k2
  have x4 : 4 * x ^ 2 = 0 := by
    linear_combination 4 * x ^ 2 * hJ - 4 * p ^ 2 * hD' + 8 * p * A 1 0 * h1 - 4 * q * x * h2
  have four : (4 : K) ≠ 0 := fun z => two (by
    have : (2 : K) * 2 = 0 := by linear_combination z
    exact mul_self_eq_zero.1 this)
  have x0 : x = 0 := by simpa [four] using x4
  subst x0
  have h1' : p * A 0 1 = 0 := by
    have : 2 * (p * A 0 1) = 0 := by linear_combination h1
    simpa [two] using this
  have h2' : p * A 1 0 = 0 := by
    have : 2 * (p * A 1 0) = 0 := by linear_combination -h2
    simpa [two] using this
  have hbc : A 0 1 * A 1 0 = 0 := by
    have : 4 * (A 0 1 * A 1 0) = 0 := by linear_combination hD'
    simpa [four] using this
  have b0 : A 0 1 = 0 := by
    have : A 0 1 ^ 2 = 0 := by
      linear_combination A 0 1 ^ 2 * hJ - p * A 0 1 * h1' + A 0 1 * q * k0 - q ^ 2 * hbc
    simpa using this
  have c0 : A 1 0 = 0 := by
    have : A 1 0 ^ 2 = 0 := by
      linear_combination A 1 0 ^ 2 * hJ - p * A 1 0 * h2' - A 1 0 * s * k0 - s ^ 2 * hbc
    simpa using this
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [b0, c0, (sub_eq_zero.1 hx)]

theorem disc_anti (two : (2 : K) ≠ 0) (J A : Matrix (Fin 2) (Fin 2) K) (h : J * J = -1) (hs : ∀ c : K, J ≠ c • 1)
    (hc : J * A = -(A * J)) (hd : A.det ≠ 0) : A.trace ^ 2 ≠ 4 * A.det := by
  obtain ⟨e, hJ⟩ := J_entries J h hs
  have k := fun i j => congrFun (congrFun hc i) j
  have k0 := k 0 0; have k1 := k 0 1; have k2 := k 1 0; have k3 := k 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, e] at k0 k1 k2 k3
  rw [Matrix.trace_fin_two]
  have t1 : J 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination k1
  have t2 : J 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination k2
  have t3 : 2 * (J 0 0 * (A 0 0 + A 1 1)) = 0 := by linear_combination k0 - k3
  have t3' : J 0 0 * (A 0 0 + A 1 1) = 0 := by simpa [two] using t3
  have t : A 0 0 + A 1 1 = 0 := by
    linear_combination (A 0 0 + A 1 1) * hJ - J 0 0 * t3' - J 1 0 * t1
  rw [t]
  intro z
  have four : (4 : K) ≠ 0 := fun z => two (by
    have : (2 : K) * 2 = 0 := by linear_combination z
    exact mul_self_eq_zero.1 this)
  exact mul_ne_zero four hd (by linear_combination -z)

theorem exists_commute_det_eq [Fintype K] (hl : Fintype.card K % 2 = 1) (two : (2 : K) ≠ 0) (a : GL (Fin 2) K)
    (h : a.val.trace ^ 2 ≠ 4 * a.val.det ∨ ∃ c : K, a.val = c • 1) (d : Kˣ) :
    ∃ X : GL (Fin 2) K, X.val.det = d ∧ X * a = a * X := by
  rcases h with h | ⟨c, hc⟩
  · have hc : a.val.det - (a.val.trace / 2) ^ 2 ≠ 0 := fun z => h (by
      field_simp at z
      linear_combination -z)
    obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic
      (f := Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 0)
      (g := Polynomial.C (a.val.det - (a.val.trace / 2) ^ 2) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
        Polynomial.C (-(d : K)))
      (Polynomial.degree_quadratic one_ne_zero) (Polynomial.degree_quadratic hc) hl
    simp at hxy
    have e : ((x - a.val.trace / 2 * y) • 1 + y • a.val).det = d := by
      rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hxy
      rw [Matrix.det_fin_two, Matrix.trace_fin_two]
      simp
      field_simp at hxy ⊢
      linear_combination hxy
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (e ▸ d.ne_zero), e, Units.ext ?_⟩
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, add_mul, mul_add]
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : K), 0; 0, 1] (by simp [Matrix.det_fin_two_of]),
      by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two_of], Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, hc]
    simp
end mat

variable {l : ℕ} [Fact l.Prime] {F : Fld} {e : ℕ → Fin 2 → Pt E₁} {ρ : Rep 2 ℤ_[l]}

theorem exJ (l2 : 2 < l) (t : Tate F E₁ e ρ) : ∃ J : Matrix (Fin 2) (Fin 2) (ZMod l), J * J = -1 ∧
    (∀ c : ZMod l, J ≠ c • 1) ∧ ∀ g ∈ Gal F, (g ii = ii → J * (md ρ g).val = (md ρ g).val * J) ∧
      (g ii = -ii → J * (md ρ g).val = -((md ρ g).val * J)) := by
  obtain ⟨f, hf⟩ := ex_f EllipticTateModule.L.pm
  obtain ⟨hex, hid, hcomp, hsc, -⟩ := (ta l _).2 e t.1
  obtain ⟨M, hM, -⟩ := hex f
  let φ := (PadicInt.toZMod (p := l)).mapMatrix (m := Fin 2)
  have zero : ∀ A, EllipticTateModule.Mx l e (0 : Pt E₁ →+ Pt E₁) A → A = 0 := fun A hA => by
    have : A + A = A := (hex 0).unique (by convert (hcomp 0 0 A A hA hA).2 using 1; funext x; simp) hA
    simpa using this
  have sum : ∀ (u v : Pt E₁ →+ Pt E₁) A B, EllipticTateModule.Mx l e u A → EllipticTateModule.Mx l e v B → (∀ Q, u Q + v Q = 0) → A + B = 0 :=
    fun u v A B hA hB h => zero _ (by convert (hcomp u v A B hA hB).2 using 1; funext Q; simp [h])
  have sq : M * M + 1 = 0 := sum (f.comp f) (AddMonoidHom.id _) _ _ (hcomp f f M M hM hM).1 hid fun Q => by
    simp [f_sq hf]
  have c1 : ∀ g ∈ Gal F, g ii = ii → M * (ρ g).val = (ρ g).val * M := fun g hg hi =>
    (hex (f.comp (ga EllipticTateModule.L.pm g))).unique (hcomp f (ga _ g) M _ hM (t.2 g hg)).1 (by
      have := (hcomp (ga EllipticTateModule.L.pm g) f _ M (t.2 g hg) hM).1
      convert this using 2; funext Q; exact (comm_p hf g hi Q).symm)
  have c2 : ∀ g ∈ Gal F, g ii = -ii → M * (ρ g).val + (ρ g).val * M = 0 := fun g hg hi =>
    sum (f.comp (ga EllipticTateModule.L.pm g)) ((ga EllipticTateModule.L.pm g).comp f) _ _ (hcomp f (ga _ g) M _ hM (t.2 g hg)).1
      (hcomp (ga EllipticTateModule.L.pm g) f _ M (t.2 g hg) hM).1 fun Q => by
        show f (act E₁ g Q) + act E₁ g (f Q) = 0
        rw [comm_m hf g hi Q]; simp
  have c3 : ∀ c : ZMod l, φ M ≠ c • 1 := fun c e' => TotallyRealModularity.SmoothingRotationAverages.complexMultiplication_not_scalar_on_torsion hf t.1 l2 c.val ((hsc f M 1 c.val hM).2 fun i j => by
    rw [pow_one, dvd_iff]
    have := congrFun (congrFun e' i) j
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Matrix.sub_apply, map_sub, this]
    fin_cases i <;> fin_cases j <;> simp)
  have mdv : ∀ g, (md ρ g).val = φ (ρ g).val := fun _ => rfl
  refine ⟨φ M, ?_, c3, fun g hg => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rw [← map_mul, eq_neg_of_add_eq_zero_left sq, map_neg, map_one]
  · rw [mdv, ← map_mul, c1 g hg hi, map_mul]
  · rw [mdv, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (c2 g hg hi)]
end TotallyRealModularity.RegularWeightMatrixLemmas
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule EllipticTateModule.TeichmullerQuadraticTwisting EllipticTateModule.SolubleExtensionBadPlaces EllipticTateModule.BigImagePersistence
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek)
open TotallyRealModularity.PrimeFieldRepresentation
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.RegularWeightMatrixLemmas
variable {l : ℕ} [Fact l.Prime] {F T : Fld} {ρb : Rep 2 (kl l)} {k₀ : Subfield (kl l)} {Y : GL (Fin 2) (kl l)}

theorem sl_r {r : Rep 2 (ZMod l)} (lg : HasLargeImage₂ (Gal T) ρb k₀ Y) (hT : F ≤ T)
    (hρ : ∀ g ∈ Gal F, ρb g = Y * mp l (it (r g)) * Y⁻¹) (t : GL (Fin 2) (ZMod l)) (ht : t.val.det = 1) :
    ∃ h ∈ Gal T, r h = t := by
  have : CharP k₀ l := (RingHom.charP_iff k₀.subtype k₀.subtype.injective l).2 inferInstance
  let ψ : ZMod l →+* k₀ := ZMod.castHom (dvd_refl l) k₀
  have hψ : ∀ x, k₀.subtype (ψ x) = io l x := fun x =>
    RingHom.congr_fun (Subsingleton.elim (k₀.subtype.comp ψ) (io l)) x
  let s : GL (Fin 2) k₀ := Matrix.GeneralLinearGroup.map ψ (it t)
  have d1 : (it t).val.det = 1 := by simpa [ht] using det_invTranspose_mul_det t
  have ds : s.val.det = 1 := by
    have : s.val.det = ψ (it t).val.det := (RingHom.map_det ψ _).symm
    rw [this, d1, map_one]
  obtain ⟨h, hh, e⟩ := lg.sl s ds
  have e2 : Matrix.GeneralLinearGroup.map k₀.subtype s = mp l (it t) := Units.ext (by
    ext i j
    exact hψ _)
  refine ⟨h, hh, ?_⟩
  have e3 := hρ h (Gal_anti hT hh)
  rw [e, G.em, e2] at e3
  exact eq_of_invTranspose_eq (mp_inj (mul_left_cancel (mul_right_cancel e3))).symm

theorem rel_eq {L : Fld} (hL : F ≤ L) {φ : G} (hφ : φ ∈ Gal L) (gen : ∀ x ∈ Gal F, modCyclotomicCharacter l x ∈ Subgroup.zpowers (modCyclotomicCharacter l φ)) :
    (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal F) := by
  have e : Gal (cyc l) = (modCyclotomicCharacter l).ker := Subgroup.ext fun g => by rw [mem_cyc, MonoidHom.mem_ker]
  rw [e, Subgroup.relIndex_ker, Subgroup.relIndex_ker]
  refine congrArg _ (congrArg _ (le_antisymm (Subgroup.map_mono (Gal_anti hL)) ?_))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := gen x hx
  exact ⟨φ ^ k, zpow_mem hφ k, by rw [map_zpow]; exact hk⟩

theorem place (hc : ChebotarevDegreeOne₂) (tF : TR F) (l2 : l ≠ 2) (sT : F ≤ tf F E₁ l) {V : Fld} {r : Rep 2 (ZMod l)} (fz : IsOpenKernelHom (Gal F) r)
    (dr : ∀ g ∈ Gal F, (r g).val.det = eb l g) (hρ : ∀ g ∈ Gal F, ρb g = Y * mp l (it (r g)) * Y⁻¹)
    (lg : HasLargeImage₂ (Gal (tf F E₁ l)) ρb k₀ Y) (fV : FiniteDimensional ℚ V) (FV : F ≤ V) (TV : tf F E₁ l ≤ V)
    (kV : ∀ g ∈ Gal V, r g = 1) : ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ (l : Zb) ∉ P ∧ (2 : Zb) ∉ P ∧ Dec P ≤ Gal F ∧
      Ine P ≤ Gal V ∧ IsFrob F P φ ∧ TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r ∧
      ∀ x ∈ Gal F, modCyclotomicCharacter l x ∈ Subgroup.zpowers (modCyclotomicCharacter l φ) := by
  have lp : l.Prime := Fact.out
  have fF := tF.1
  have hr := fz.1
  have two : (2 : ZMod l) ≠ 0 := fun h => l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1
    ((ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)))
  have oF := ovr F
  obtain ⟨-, -, -, tor, tat⟩ := EllipticTateModule.L.existenceProperty F E₁ oF
  obtain ⟨⟨e₁, ρ₁, T₁⟩, tq⟩ := tat l
  obtain ⟨hom, -, -, isoρ⟩ := tq e₁ ρ₁ T₁
  have mh := TotallyRealModularity.SmoothingRotationAverages.isHom_modReduction hom
  have m1 : ∀ {g}, g ∈ Gal (tf F E₁ l) → md ρ₁ g = 1 := fun hg => md_eq_one_of_mem_gal_torsionField EllipticTateModule.L.existenceProperty oF T₁ hg
  have eT : ∀ {g}, g ∈ Gal (tf F E₁ l) → modCyclotomicCharacter l g = 1 := fun {g} hg => Units.ext (by
    have := TotallyRealModularity.SmoothingRotationAverages.det_modReduction_eq_modCyclotomic fF T₁ (Gal_anti sT hg)
    rw [m1 hg] at this
    simpa using (show (modCyclotomicCharacter l g : ZMod l) = _ from this.symm))
  obtain ⟨⟨γ, g₀, gF, rfl⟩, hgen⟩ := IsCyclic.exists_generator (α := (Gal F).map (modCyclotomicCharacter l))
  obtain ⟨h, hT, rh⟩ := sl_r lg sT hρ ((r g₀)⁻¹ * md ρ₁ g₀) (by
    have c : ((r g₀)⁻¹).val.det * (r g₀).val.det = 1 := by rw [← Matrix.det_mul, ← Units.val_mul]; simp
    rw [Units.val_mul, Matrix.det_mul, TotallyRealModularity.SmoothingRotationAverages.det_modReduction_eq_modCyclotomic fF T₁ gF, ← dr g₀ gF, c])
  have hF := Gal_anti sT hT
  have gg : g₀ * h ∈ Gal F := mul_mem gF hF
  have r1 : r (g₀ * h) = md ρ₁ g₀ := by rw [hr _ gF _ hF, rh]; group
  have m2 : md ρ₁ (g₀ * h) = md ρ₁ g₀ := by rw [mh _ gF _ hF, m1 hT, mul_one]
  have e2 : modCyclotomicCharacter l (g₀ * h) = modCyclotomicCharacter l g₀ := by rw [map_mul, eT hT, mul_one]
  obtain ⟨P, hP, o, d, i, φ, f, e⟩ := hc F V FV fV _ gg (insert l (insert 2 ∅))
  obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o
  have o3 : (2 : Zb) ∉ P := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).1
  have φF := f.1
  have eF := Gal_anti FV e
  have eT' := Gal_anti TV e
  have rφ : r φ = md ρ₁ g₀ := by
    have := hr φ φF _ eF
    rw [mul_inv_cancel_left, kV _ e, mul_one] at this
    rw [← this, r1]
  have mφ : md ρ₁ φ = md ρ₁ g₀ := by
    have := mh φ φF _ eF
    rw [mul_inv_cancel_left, m1 eT', mul_one] at this
    rw [← this, m2]
  have eφ : modCyclotomicCharacter l φ = modCyclotomicCharacter l g₀ := by
    have := congrArg (modCyclotomicCharacter l) (mul_inv_cancel_left φ (g₀ * h))
    rw [map_mul, eT eT', mul_one] at this
    rw [this, e2]
  have eq : md ρ₁ φ = r φ := mφ.trans rφ.symm
  have hM : (md ρ₁ φ).val.trace ^ 2 ≠ 4 * (md ρ₁ φ).val.det ∨ ∃ c : ZMod l, (md ρ₁ φ).val = c • 1 := by
    obtain ⟨J, j2, js, jc⟩ := exJ (by have := lp.two_le; omega) T₁
    rcases TotallyRealModularity.SmoothingRotationAverages.galois_ii_eq_or_eq_neg φ with hi | hi
    · exact disc_comm two J _ j2 js ((jc φ φF).1 hi)
    · exact .inl (disc_anti two J _ j2 js ((jc φ φF).2 hi) (Matrix.isUnits_det_units _).ne_zero)
  have fzl : ∀ s : Rep 2 (ZMod l), IsOpenKernelHom (Gal F) s → IsOpenKernelHom (loc F P) s := fun s h =>
    ⟨fun a ha b hb => h.1 a ha.2 b hb.2, let ⟨N, fN, hN⟩ := h.2; ⟨N, fN, fun g hg => hN g ⟨hg.1.2, hg.2⟩⟩⟩
  have fzm : IsOpenKernelHom (Gal F) (md ρ₁) := ⟨mh, tf F E₁ l, (tor l lp.ne_zero).1, fun g hg => m1 hg.2⟩
  obtain ⟨a, ga⟩ := good F hP o3
  have um : Unram F P (md ρ₁) := fun g hg => by
    have := (EllipticTateModule.L.tateModuleGoodReduction₂ l F E₁ e₁ ρ₁ P a oF T₁ hP ga o1).1 g hg
    simp [md, this]
  have ur : Unram F P r := fun g hg => kV g (i hg.1)
  have hL := EllipticTateModule.li1 EllipticTateModule.ine
  have iso := (hL l F P φ (md ρ₁) r l2 fF hP f (fzl _ fzm) (fzl r fz) um ur).1 (by rw [eq]) (by rw [eq])
    (hM.imp id fun ⟨c, h⟩ => ⟨⟨c, h⟩, c, by rw [← eq]; exact h⟩)
  refine ⟨P, φ, hP, o1, o3, d, i, f, fun e ρ T => ?_, fun δ => ?_, fun x hx => ?_⟩
  · obtain ⟨X, hX⟩ := (tat l).2 e ρ T |>.2.2.2 e₁ ρ₁ T₁
    obtain ⟨Z, hZ⟩ := iso
    refine ⟨Z * Matrix.GeneralLinearGroup.map PadicInt.toZMod X, fun g hg => ?_⟩
    rw [hZ g hg]
    show _ * Matrix.GeneralLinearGroup.map PadicInt.toZMod (ρ₁ g) * _ = _
    rw [hX g hg.2]
    simp only [md, map_mul, map_inv]
    group
  · have hcard : Fintype.card (ZMod l) % 2 = 1 := by
      rw [ZMod.card]; exact Nat.odd_iff.1 (lp.odd_of_ne_two l2)
    obtain ⟨X, hd, hX⟩ := exists_commute_det_eq hcard two (r φ) (by rw [← eq]; exact hM) δ
    refine ⟨X, hd, fun g hg => ?_⟩
    obtain ⟨m, e', -⟩ := EllipticTateModule.InertPlaceTraceZero.pw EllipticTateModule.ine r r fF hP f (fzl r fz) (fzl r fz) ur ur g hg
    rw [e']
    exact (Commute.pow_right hX m).eq
  · obtain ⟨k, hk⟩ := hgen ⟨modCyclotomicCharacter l x, x, hx, rfl⟩
    refine ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    simpa [eφ] using this
end TotallyRealModularity.RegularWeightMatrixLemmas
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
open EllipticTateModule (IsOpenKernelHom IsEllipticCurveOver GoodAt Tate du md E₁ IsComplexConjugation₄ tf TorIso SplC)
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek ResidualPotAutomorphyCyclotomicDegree PotAutomorphyCyclotomicImplication LgK IntersectionSolubleTotallyReal)
set_option linter.unusedSectionVars false
noncomputable section
open TotallyRealModularity.PrimeFieldRepresentation
namespace TotallyRealModularity.G
theorem residual_potential_automorphy_cyclotomic_implication : PotAutomorphyCyclotomicImplication := by
  intro ym mf kp sk se ch bx cu hS gl l _ F X ι ρb k₀ Y hl tF fX gX rs dt
  have lp : l.Prime := Fact.out
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨r, fz, dr, hρ⟩ := ex_r rs dt
  have sT := (se l F l2 tF).1
  obtain ⟨hr, Nr, fNr, kr⟩ := id fz
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup (fd_sup fX fF) (fd_sup sT.2.1 fNr))
  have FV : F ≤ V := (le_sup_right.trans le_sup_left).trans le
  have XV : X ≤ V := (le_sup_left.trans le_sup_left).trans le
  have TV : tf F E₁ l ≤ V := (le_sup_left.trans le_sup_right).trans le
  have kV : ∀ g ∈ Gal V, r g = 1 := fun g hg =>
    kr g ⟨Gal_anti FV hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨S₀, aS, cS⟩ := SolubleFieldChebotarev.exT ch (insert l (insert 2 ∅)) hr le_rfl FV TV fV kV
  have lgT : HasLargeImage₂ (Gal (tf F E₁ l)) ρb k₀ Y := (kp l F ρb k₀ Y (by omega) fF rs.fz rs.lg).2.1 _ sT
  obtain ⟨P₀, φ₀, mP₀, l₀P, t₀P, dP₀, iP₀, fP₀, toP₀, ceP₀, gen⟩ := TotallyRealModularity.RegularWeightMatrixLemmas.place ch tF l2 sT.1 fz dr hρ lgT fV FV TV kV
  obtain ⟨l₀, hl₀, h5, hne⟩ : ∃ l₀ : ℕ, Fact l₀.Prime ∧ 5 < l₀ ∧ l₀ ≠ l := by
    by_cases h : l = 7
    · exact ⟨11, ⟨by norm_num⟩, by norm_num, by omega⟩
    · exact ⟨7, ⟨by norm_num⟩, by norm_num, fun e => h e.symm⟩
  have oF := EllipticTateModule.TeichmullerQuadraticTwisting.ovr F
  obtain ⟨e₀, ρ₀, T₀⟩ := ((EllipticTateModule.L.existenceProperty F E₁ oF).2.2.2.2 l₀).1
  have mS : ∀ P ∈ insert P₀ S₀, P.IsMaximal ∧ Dec P ≤ Gal F := fun P hP => by
    rcases Finset.mem_insert.1 hP with rfl | h
    · exact ⟨mP₀, dP₀⟩
    · exact ⟨(aS P h).max, (aS P h).dec⟩
  obtain ⟨F', A, hF', tF', oA, hP', -, iA⟩ := ym l₀ l F E₁ e₀ ρ₀ r (insert P₀ S₀) (fun _ => E₁) tF oF h5 (by omega) hne T₀ fz dr
    fun P hP => by
      rcases Finset.mem_insert.1 hP with rfl | h
      · exact ⟨mP₀, oF, EllipticTateModule.TeichmullerQuadraticTwisting.good F mP₀ t₀P, .inl rfl, toP₀, ceP₀⟩
      have a := aS P h
      obtain ⟨φ, f, c, hc, c1, c2⟩ := a.fr
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp a.off
      have o3 : (2 : Zb) ∉ P := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).1
      exact ⟨a.max, oF, EllipticTateModule.TeichmullerQuadraticTwisting.good F a.max o3, .inl rfl, (se l F l2 tF).2 r P φ c fz dr a.max o1 o3
        (fun g hg => kV g (a.ine hg.1)) f hc c1 c2⟩
  obtain ⟨K', gK', lK', tK', -, dK'⟩ := SolubleFieldChebotarev.core (l := l) hF' tF'
  have gFF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨K, E₀, gK, lK, bs, dL⟩ := exists_galois_field_split_quadratic_compositum (S := insert P₀ S₀) tK' gK' fun P hP => ⟨(mS P hP).1, dK' P fun x hx y hy =>
    (hP' P hP x hx).1 ⟨hy, SolubleFieldChebotarev.dec_smul gFF hx (mS P hP).2 hy⟩⟩
  have iq : ImaginaryQuadratic E₀ := by
    obtain ⟨d, δ, a, b, c⟩ := bs.2.1
    exact ⟨d, δ, by omega, b, c⟩
  have tK := bs.1
  have nK : NumberField K := { to_finiteDimensional := tK.1 }
  have := tK.2
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup tK.1 iq.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fL }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK iq).2
  have gL : GalOver F (K ⊔ E₀) := ⟨gK.1.trans le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨gK.2 g hg h (mem_Gal_sup.1 hh).1, by simpa using iq.conj g⁻¹ (mem_Gal_sup.1 hh).2⟩⟩
  have FL := gL.1
  have dS : ∀ P ∈ S₀, Dec P ≤ Gal (K ⊔ E₀) := fun P h => dL P (Finset.mem_insert_of_mem h)
  have cl : ∀ g ∈ Gal F, SolubleFieldChebotarev.ActsOnTorsionAsOneOrComplexConj (tf F E₁ l) r g → ∃ h ∈ Gal (K ⊔ E₀), h⁻¹ * g ∈ Gal X := fun g a b => by
    obtain ⟨P, hP, φ, d, m⟩ := cS g a b
    exact ⟨φ, dS P hP d, Gal_anti XV m⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, IsComplexConjugation₄ c := by
    obtain ⟨c, φ, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    exact ⟨c, φ, hc⟩
  have cF : c₀ ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc₀
  obtain ⟨φ₁, φL, φr⟩ : ∃ φ ∈ Gal (K ⊔ E₀), φ ∈ Gal F ∧ ρb φ = ρb c₀ := by
    obtain ⟨P, hP, φ, d, m⟩ := cS c₀ cF ⟨c₀, .inr hc₀, by simp, rfl⟩
    have φF := (aS P hP).dec d
    have e : r c₀ = r φ := by
      have := hr φ φF _ (Gal_anti FV m)
      rw [mul_inv_cancel_left, kV _ m, mul_one] at this
      exact this
    exact ⟨φ, dS P hP d, φF, by rw [hρ φ φF, hρ c₀ cF, e]⟩
  have lgL : HasLargeImage₂ (Gal (K ⊔ E₀)) ρb k₀ Y := (kp l F ρb k₀ Y (by omega) fF rs.fz rs.lg).2.2.1 _ gL
    ⟨φ₁, φL, fun z => by rw [φr.2]; exact not_scalar l2 rs.fz.1 hc₀ cF (dt c₀ cF) z⟩
  have fzL : IsOpenKernelHom (Gal (K ⊔ E₀)) ρb := ⟨fun a ha b hb => rs.fz.1 a (Gal_anti FL ha) b (Gal_anti FL hb),
    let ⟨N, fN, hN⟩ := rs.fz.2; ⟨N, fN, fun g hg => hN g ⟨Gal_anti FL hg.1, hg.2⟩⟩⟩
  have irL := (kp l _ ρb k₀ Y (by omega) fL fzL lgL).1.1
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := sk l F (tf F E₁ l) (K ⊔ E₀) X ρb k₀ Y (by omega) tF sT fL fX gL gX rs.fz rs.lg lgL
    (fun g hg e => cl g (Gal_anti sT.1 hg) ⟨1, .inl rfl, by simpa using hg, by
      have a : mp l (it (r g)) = mp l (it 1) := by
        have := hρ g (Gal_anti sT.1 hg)
        rw [e] at this
        rw [invTranspose_one, map_one]
        have h2 : Y⁻¹ * 1 * Y = mp l (it (r g)) := by rw [this]; group
        rw [← h2]; group
      rw [eq_of_invTranspose_eq (mp_inj a), SmoothingRotationAverages.hom_one hr]⟩)
    fun c hc => cl c (PolarisedDeformation.hf.tr_conj tF hc) ⟨c, .inr hc, by simp, rfl⟩
  have FK : F' ≤ K := lK'.trans lK
  have oK : IsEllipticCurveOver K A := EllipticTateModule.SolubleExtensionBadPlaces.isEllipticCurveOver_mono FK tK.1 oA
  obtain ⟨e, ρ, hT⟩ := ((EllipticTateModule.L.existenceProperty F' A oA).2.2.2.2 l).1
  have iso : Iso (Gal (K ⊔ E₀)) ρb (red (du ρ)) := iso_red (fun g hg => hρ g (Gal_anti FL hg))
    ((iA e ρ hT).mono (Gal_anti (FK.trans le_sup_left)))
  obtain ⟨π, c, ra, at'⟩ := aut mf bx cu hS gl (le_sup_left : K ≤ K ⊔ E₀) bs.2.2.1.1 bs.2.2.2 oK
    (⟨hT.1, fun g hg => hT.2 g (Gal_anti FK hg)⟩ : Tate K A e ρ) ι (AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso iso irL)
  have nF : NumberField F := { to_finiteDimensional := fF }
  exact ⟨K, E₀, _, nL, cL, rfl, gK, tK, iq, lgL, ⟨π, du ρ, c, ra, at', iso⟩,
    TotallyRealModularity.RegularWeightMatrixLemmas.rel_eq FL (dL P₀ (Finset.mem_insert_self _ _) (frob_Dec fP₀)) gen, B, b1, b2,
    bs.2.2.2 ▸ PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield b2 b3, b4, b5⟩
end TotallyRealModularity.G
end
end
section

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace TotallyRealModularity.RegularWeightAssembly
variable {p : ℕ} [Fact p.Prime]

instance : CharP (ladicResidueField p) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 PrimeFieldDeRhamLemmas.p_zero

end TotallyRealModularity.RegularWeightAssembly

end
end
