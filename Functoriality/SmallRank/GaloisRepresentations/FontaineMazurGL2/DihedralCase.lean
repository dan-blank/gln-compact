import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualSystem
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CompatibleSystems
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G EllipticTateModule.BigImagePersistence
noncomputable section
namespace TotallyRealModularity.ResidualCompatibleSystem
variable {l : ℕ} [Fact l.Prime]

theorem tr_ne {K : Type} [Field K] (h : GL (Fin 2) K) (ho : (h ^ 2).val.trace ^ 2 ≠ 4 * (h ^ 2).val.det) :
    h.val.trace ≠ 0 := fun t0 => ho (by
  rw [Units.val_pow_eq_pow_val, ps_tr, Matrix.det_pow, t0]
  simp only [ps]
  ring)

theorem card_img {k : Fld} {r : G → GL (Fin 2) (ZMod l)} (h : IsHom (Gal k) r) {H : Subgroup G} (hH : H ≤ Gal k) :
    Nat.card (r '' (H : Set G)) ∣ Nat.card (img h) := by
  let J : Subgroup (GL (Fin 2) (ZMod l)) :=
    { carrier := r '' (H : Set G)
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, h a (hH ha) b (hH hb)⟩
      one_mem' := ⟨1, one_mem _, r_one h⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, eq_inv_of_mul_eq_one_left (by
          rw [← h _ (hH (inv_mem ha)) _ (hH ha), inv_mul_cancel, r_one h])⟩ }
  have hJ : J ≤ img h := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, hH ha, rfl⟩
  exact Subgroup.card_dvd_of_le hJ

variable {u : ℕ} {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}

theorem md_eq_one_of_mem_inertia (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) {P : Ideal Zb} (hP : P.IsMaximal) (ho : Off B P) (hl : (l : Zb) ∉ P)
    {g : G} (hg : g ∈ Ine P ⊓ Gal k) : md ρ g = 1 := by
  show Matrix.GeneralLinearGroup.map _ _ = 1
  rw [(mb.frob P hP ho hl).1 g hg, map_one]

theorem exK (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) (hfd : FiniteDimensional ℚ k) (hmd : IsHom (Gal k) (md ρ))
    {H₀ : Subgroup (GL (Fin 2) (ZMod l))} (h2 : H₀.relIndex (img hmd) = 2)
    (hle : H₀ ≤ img hmd) (htr : ∀ h ∈ img hmd, h ∉ H₀ → h.val.trace = 0)
    (hin : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ x ∈ Ine P, md ρ x ∈ H₀) :
    ∃ K : Fld, IsQuadraticExtensionFld k K ∧ k.relfinrank K = 2 ∧ (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) ∧
      ∀ g ∈ Gal k, g ∉ Gal K → (md ρ g).val.trace = 0 := by
  have hinv : ∀ g ∈ Gal k, md ρ g⁻¹ = (md ρ g)⁻¹ := fun g hg => eq_inv_of_mul_eq_one_left (by
    rw [← hmd _ (inv_mem hg) _ hg, inv_mul_cancel, r_one hmd])
  let S : Subgroup G :=
    { carrier := {g | g ∈ Gal k ∧ md ρ g ∈ H₀}
      mul_mem' := fun {x y} a b => ⟨mul_mem a.1 b.1, by rw [hmd x a.1 y b.1]; exact mul_mem a.2 b.2⟩
      one_mem' := ⟨one_mem _, by rw [r_one hmd]; exact one_mem _⟩
      inv_mem' := fun {x} a => ⟨inv_mem a.1, by rw [hinv x a.1]; exact inv_mem a.2⟩ }
  obtain ⟨N, hN, hr⟩ := exists_finite_md_eq_one₂ (hom_of mb.rep) (cont_of mb.rep)
  have fd2 : FiniteDimensional ℚ (N ⊔ k : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨K, hK, e⟩ := fld_of_sub (N := N ⊔ k) S fd2 fun g hg => by
    have g1 : g ∈ Gal k := Gal_anti le_sup_right hg
    refine ⟨g1, ?_⟩
    rw [hr g ⟨g1, Gal_anti le_sup_left hg⟩]; exact one_mem _
  have hk : k ≤ K := fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (e.le hg).1 x hx
  have hmem : ∀ g, g ∈ Gal K ↔ g ∈ Gal k ∧ md ρ g ∈ H₀ := fun g => by rw [e]; rfl
  have hi : ∀ g ∈ Gal k, md ρ g ∈ img hmd := fun g hg => ⟨g, hg, rfl⟩
  have h2' : (H₀.subgroupOf (img hmd)).index = 2 := h2
  have two : ∀ g ∈ Gal k, ∀ y ∈ Gal k, g ∉ Gal K → y ∉ Gal K → g * y ∈ Gal K := fun g hg y hy a b => by
    have a' : md ρ g ∉ H₀ := fun c => a ((hmem g).2 ⟨hg, c⟩)
    have b' : md ρ y ∉ H₀ := fun c => b ((hmem y).2 ⟨hy, c⟩)
    have := (Subgroup.mul_mem_iff_of_index_two h2' (a := ⟨_, hi g hg⟩) (b := ⟨_, hi y hy⟩)).2
      (by simp only [Subgroup.mem_subgroupOf]; exact iff_of_false a' b')
    rw [Subgroup.mem_subgroupOf] at this
    refine (hmem _).2 ⟨mul_mem hg hy, ?_⟩
    rw [hmd g hg y hy]
    exact this
  have ne : ∃ s ∈ Gal k, s ∉ Gal K := by
    obtain ⟨⟨_, g, hg, rfl⟩, hx⟩ := Subgroup.index_eq_two_iff.1 h2'
    have := hx 1
    simp only [one_mul, one_mem] at this
    rcases this with ⟨-, c⟩ | ⟨-, c⟩
    · exact absurd trivial c
    · exact ⟨g, hg, fun d => c (Subgroup.mem_subgroupOf.2 ((hmem g).1 d).2)⟩
  have qd : IsQuadraticExtensionFld k K := ⟨hk, hK, two, ne⟩
  refine ⟨K, qd, ?_, fun P hP ho g hg => ?_, fun g hg h => htr _ (hi g hg) fun c => h ((hmem g).2 ⟨hg, c⟩)⟩
  · have := hK
    have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hfd }
    rw [(relfinrank_eq hk).1]
    exact StableLatticeIwasawa.relIndex_gal_eq_two qd
  · refine (hmem g).2 ⟨hg.2, ?_⟩
    by_cases hl : (l : Zb) ∈ P
    · exact hin P hP hl g hg.1
    · rw [md_eq_one_of_mem_inertia mb hP ho hl hg]; exact one_mem _

theorem false_of_dihedral_trace_zero (hI : EllipticTateModule.T.AbelianInertiaImages) {K : Fld} (hfd : FiniteDimensional ℚ k) (hM : FiniteDimensional ℚ M)
    (ha : ∀ P, IsIntegral ℤ (a P)) (hK : FiniteDimensional ℚ K)
    (hD : ¬ ∀ P : Ideal Zb, P.IsMaximal → Off B P → ¬ loc k P ≤ Gal K → a P = 0) :
    ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]), b < l → CrystallineSystemMemberOddWeight u k M a B lam ρ →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → (md ρ g).val.trace = 0) → False := by
  have : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := hM }
  simp only [not_forall] at hD
  obtain ⟨P, hP, ho, hnl, a0⟩ := hD
  obtain ⟨b, hb⟩ := nat_bound hP
  obtain ⟨b', hb'⟩ := avoid0 (fun σ : M →+* ℂ => σ (a P)) (fun σ => (map_ne_zero σ).2 a0)
    fun σ => (ha P).map σ.toIntAlgHom
  refine ⟨b + b', fun l _ lam ρ hl mb hu had => ?_⟩
  have hlP := hb l Fact.out (by omega)
  obtain ⟨g, hg, hgK⟩ := SetLike.not_le_iff_exists.1 hnl
  obtain ⟨φ, hφ⟩ := hI.2.2.1 k P hfd hP
  obtain ⟨-, h4⟩ := hI.2.2.2 k K P φ hfd hK hP hφ
  obtain ⟨m, i, h, hi, hh, rfl⟩ := h4 g hg
  have hφK : φ ∉ Gal K := fun hc =>
    hgK (mul_mem (mul_mem (pow_mem hc m) (hu P hP ho hi)) hh)
  have hK' : φ⁻¹ ∉ Gal K := fun c => hφK (by simpa using inv_mem c)
  have t := had _ (inv_mem hφ.1) hK'
  rw [trace_md] at t
  obtain ⟨j⟩ := ex_j l
  exact hb' l (by omega) j _ (j.comp lam) (congrArg j ((mb.frob P hP ho hlP).2 φ hφ)) t

end TotallyRealModularity.ResidualCompatibleSystem
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence TotallyRealModularity.G
noncomputable section
namespace TotallyRealModularity.ResidualCompatibleSystem
variable {l : ℕ} [Fact l.Prime]

theorem lift_gl {K L : Type} [Field K] [Field L] (f : K →+* L) (X : GL (Fin 2) L)
    (h : ∀ i j, X.val i j ∈ f.range) : ∃ x : GL (Fin 2) K, Matrix.GeneralLinearGroup.map f x = X := by
  choose A hA using h
  let M : Matrix (Fin 2) (Fin 2) K := A
  have e : M.map f = X.val := by ext i j; exact hA i j
  have d : M.det ≠ 0 := fun h0 => by
    have := RingHom.map_det f M
    have e2 : (f.mapMatrix M).det = X.val.det := by
      rw [show f.mapMatrix M = X.val from e]
    rw [h0, map_zero, e2] at this
    exact (Matrix.GeneralLinearGroup.det X).ne_zero (by simpa using this.symm)
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M d, Units.ext e⟩

theorem bot_range {x : kl l} (h : x ∈ (⊥ : Subfield (kl l))) : x ∈ (zmodCastToCharField l).range :=
  (bot_le : (⊥ : Subfield (kl l)) ≤ (zmodCastToCharField l).fieldRange) h

theorem jz_mem_primeField (z : ZMod l) : zmodCastToCharField l z ∈ (⊥ : Subfield (kl l)) := by
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact natCast_mem _ _

def jq (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Ql l := (algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom

theorem jq_injective : Function.Injective (jq l) := fun a b e =>
  Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective e)

theorem gen_ext (r : G → GL (Fin 2) ℤ_[l]) : gen (repOverIntegralClosure r) = FontaineMazurStatements.ext r :=
  funext fun g => Units.ext (Matrix.ext fun i j => rfl)

theorem adjoin_eta_dense_ext (r : G → GL (Fin 2) ℤ_[l]) : AutomorphyLifting.LiftingStatements.gen (repOverIntegralClosure r) = FontaineMazurStatements.ext r :=
  funext fun g => Units.ext (Matrix.ext fun i j => rfl)

theorem ext_tr (r : G → GL (Fin 2) ℤ_[l]) (g : G) : (FontaineMazurStatements.ext r g).val.trace = jq l (r g).val.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; rfl

theorem ext_det (r : G → GL (Fin 2) ℤ_[l]) (g : G) : (FontaineMazurStatements.ext r g).val.det = jq l (r g).val.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]; rfl

theorem generalLinearGroup_map_jq_injective : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) (jq l)) := fun a b e =>
  Units.ext (Matrix.ext fun i j => jq_injective (by
    have : (Matrix.GeneralLinearGroup.map (n := Fin 2) (jq l) a).val i j =
      (Matrix.GeneralLinearGroup.map (n := Fin 2) (jq l) b).val i j := by rw [e]
    exact this))

theorem map_det' {A C : Type} [CommRing A] [CommRing C] (f : A →+* C) (x : GL (Fin 2) A) :
    (Matrix.GeneralLinearGroup.map f x).val.det = f x.val.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]; rfl

variable {u : ℕ} {F M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {r : G → GL (Fin 2) ℤ_[l]}

theorem large_of (h : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal F, md r g = s) :
    FontaineMazurStatements.HasLargeImageOverPrimeField F (AutomorphyLifting.LiftingStatements.red (repOverIntegralClosure r)) := by
  have rd : ∀ g, AutomorphyLifting.LiftingStatements.red (repOverIntegralClosure r) g = Matrix.GeneralLinearGroup.map (zmodCastToCharField l) (md r g) := red_zR_eq_map_jz r
  refine ⟨1, fun g _ i j => ?_, fun s hs hb => ?_⟩
  · rw [inv_one, one_mul, mul_one, rd]; exact jz_mem_primeField _
  · obtain ⟨x, hx⟩ := lift_gl (zmodCastToCharField l) s fun i j => bot_range (hb i j)
    have dx : x.val.det = 1 := (zmodCastToCharField l).injective (by rw [← map_det', hx, hs, map_one])
    obtain ⟨g, hg, e⟩ := h x dx
    exact ⟨g, hg, by rw [inv_one, one_mul, mul_one, rd, e, hx]⟩

end TotallyRealModularity.ResidualCompatibleSystem

end
end
