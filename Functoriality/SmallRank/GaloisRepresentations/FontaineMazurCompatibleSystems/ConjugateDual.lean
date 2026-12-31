import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
import Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.TameGenerator
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section rep
open AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {l n : ℕ} [Fact l.Prime]

lemma cyclotomicChar_eq_one_of_mem_inertia₂ {P : Ideal Zb} (hP : P.IsMaximal) (h : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) : eps l g = 1 := by
  have := hP
  rw [WeilDeligneTheory.eps_eq, WeilDeligneTheory.epsH_eq_one_of_mem_inertia h hg]; simp

lemma eps_ne' (g : G) : eps l g ≠ 0 := by
  rw [WeilDeligneTheory.eps_eq]; exact ((WeilDeligneTheory.padicCyclotomicCharacter₃ l g).isUnit.map (WeilDeligneTheory.iQ l)).ne_zero
lemma eps_mul'' (g h : G) : eps l (g * h) = eps l g * eps l h := by simp [WeilDeligneTheory.eps_eq]
lemma eps_one' : eps l 1 = 1 := by simp [WeilDeligneTheory.eps_eq]

end rep
end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open LarsenPink

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Ideal Zb} {p : ℕ}

theorem exists_inertia_moves_kummer_root (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {r : ℕ} (hr : r.Prime) (hc : r.Coprime p)
    {k : Fld} [NumberField k] [FiniteDimensional ℚ k] (u : kˣ) (ho : ¬ (r : ℤ) ∣ ord (placeUnderMaximalIdeal₃ k P) u) {y : Qb}
    (hy : y ^ r = ((u : k) : Qb)) : ∃ g ∈ Ine P ⊓ Gal k, g y ≠ y := by
  by_contra! H
  have := fd_cyc hr.pos
  have := fd_adjoin y
  have y0 : y ≠ 0 := fun e => by
    rw [e, zero_pow hr.ne_zero] at hy
    exact u.ne_zero (Subtype.ext hy.symm)
  have fixu : ∀ g ∈ Gal k, g ((u : k) : Qb) = (u : k) := fun g hg => mem_Gal.1 hg _ (u : k).2
  have hG : GalOver k (k ⊔ (AutomorphyLiftingStatement.cyc r ⊔ IntermediateField.adjoin ℚ {y})) := by
    refine ⟨le_sup_left, fun g hg x hx => ?_⟩
    rw [mem_Gal_sup, mem_Gal_sup, mem_Gal_cyc, mem_Gal_adjoin] at hx ⊢
    refine ⟨mul_mem (mul_mem hg hx.1) (inv_mem hg), fun z hz => ?_, ?_⟩
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hx.2.1 _ (by rw [← map_pow, hz, map_one])]
      exact g.apply_symm_apply z
    · have e0 : (g⁻¹ y / y) ^ r = 1 := by
        rw [div_pow, ← map_pow, hy, fixu _ (inv_mem hg), div_self (by exact_mod_cast fun e => u.ne_zero (Subtype.ext e))]
      have e1 : g⁻¹ y = g⁻¹ y / y * y := by field_simp
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e1, map_mul x, hx.2.1 _ e0, hx.2.2, ← e1]
      exact g.apply_symm_apply y
  exact ho (dvd_ord hG (P := P) (fun g hg => mem_Gal_sup.2 ⟨hg.2, mem_Gal_sup.2 ⟨mem_Gal_cyc.2 fun z hz =>
    inertia_fixes_root_of_unity hP hp h hc hz hg.1, mem_Gal_adjoin.2 (H g hg)⟩⟩) (r := r) u (y := y)
    ((le_sup_right : _ ≤ k ⊔ _) ((le_sup_right : _ ≤ AutomorphyLiftingStatement.cyc r ⊔ _)
      (IntermediateField.mem_adjoin_simple_self ℚ y))) hy)

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open LarsenPink

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Ideal Zb} {p : ℕ} {k : Fld} [NumberField k]

theorem ex_pow (T : Finset (Ideal Zb)) (hm : ∀ P ∈ T, P.IsMaximal)
    (hi : ∀ P ∈ T, ∀ P' ∈ T, P.under (𝓞 k) = P'.under (𝓞 k) → P = P') (a : Ideal Zb → ℕ) :
    ∃ c : 𝓞 k, c ≠ 0 ∧ ∀ P ∈ T, c ∈ (P.under (𝓞 k)) ^ a P ∧ c ∉ (P.under (𝓞 k)) ^ (a P + 1) := by
  have nb : ∀ P ∈ T, P.under (𝓞 k) ≠ ⊥ := fun P hP => by
    have := hm P hP
    exact under_ne_bot k P
  have nt : ∀ P ∈ T, P.under (𝓞 k) ≠ ⊤ := fun P hP => by
    have := hm P hP
    exact (inferInstance : (P.under (𝓞 k)).IsMaximal).ne_top
  have ex : ∀ P : T, ∃ x : 𝓞 k, x ∈ (P.1.under (𝓞 k)) ^ a P.1 ∧ x ∉ (P.1.under (𝓞 k)) ^ (a P.1 + 1) := fun P =>
    Ideal.exists_mem_pow_notMem_pow_succ _ (nb _ P.2) (nt _ P.2) _
  choose x hx using ex
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun P => P.under (𝓞 k))
    (fun P => a P + 1) (fun P hP => by
      have := hm P hP
      exact Ideal.prime_of_isPrime (nb P hP) inferInstance)
    (fun P hP P' hP' ne e => ne (hi P hP P' hP' e)) x
  have spec : ∀ P ∈ T, y ∈ (P.under (𝓞 k)) ^ a P ∧ y ∉ (P.under (𝓞 k)) ^ (a P + 1) := fun P hP => by
    have d := hy P hP
    have le : (P.under (𝓞 k)) ^ (a P + 1) ≤ (P.under (𝓞 k)) ^ a P := Ideal.pow_le_pow_right (Nat.le_succ _)
    have s1 := hx ⟨P, hP⟩
    refine ⟨?_, fun c => s1.2 ?_⟩
    · have := Ideal.add_mem _ (le d) s1.1
      simpa using this
    · have := Ideal.sub_mem _ c d
      simpa using this
  by_cases h0 : y = 0
  · by_cases hT : T.Nonempty
    · obtain ⟨P, hP⟩ := hT
      exact absurd (h0 ▸ Ideal.zero_mem _) (spec P hP).2
    · refine ⟨1, one_ne_zero, fun P hP => absurd ⟨P, hP⟩ hT⟩
  · exact ⟨y, h0, spec⟩

lemma ord_eq [P.IsMaximal] {c : 𝓞 k} {a : ℕ} (u : kˣ) (hu : (u : k) = c) (h1 : c ∈ (P.under (𝓞 k)) ^ a)
    (h2 : c ∉ (P.under (𝓞 k)) ^ (a + 1)) : ord (placeUnderMaximalIdeal₃ k P) u = a := by
  set v := placeUnderMaximalIdeal₃ k P
  have val : v.valuation k (u : k) = v.intValuation c := by rw [hu]; exact v.valuation_of_algebraMap c
  have ne : v.intValuation c ≠ 0 := by
    rw [← val, Valuation.ne_zero_iff]; exact u.ne_zero
  have a1 : v.intValuation c ≤ WithZero.exp (-(a : ℤ)) := (v.intValuation_le_pow_iff_mem c a).2 h1
  have a2 : ¬ v.intValuation c ≤ WithZero.exp (-((a + 1 : ℕ) : ℤ)) := mt (v.intValuation_le_pow_iff_mem c _).1 h2
  rw [← WithZero.exp_log ne, WithZero.exp_le_exp] at a1 a2
  rw [ord, val]
  push_cast at a2
  omega

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n : ℕ}

lemma sub_mul' {A : Type} [CommRing A] (τ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) A) :
    (1 : Matrix (Fin n) (Fin n) A).submatrix τ id * M = M.submatrix τ id := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
lemma mul_sub' {A : Type} [CommRing A] (τ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) A) :
    M * (1 : Matrix (Fin n) (Fin n) A).submatrix τ.symm id = M.submatrix id τ := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]

def pw {A : Type} [CommRing A] (τ : Equiv.Perm (Fin n)) : GL (Fin n) A :=
  ⟨(1 : Matrix (Fin n) (Fin n) A).submatrix τ id, (1 : Matrix (Fin n) (Fin n) A).submatrix τ.symm id,
    by rw [mul_sub']; ext i j; simp [Matrix.one_apply],
    by
      have := mul_sub' τ.symm ((1 : Matrix (Fin n) (Fin n) A).submatrix τ.symm id)
      rw [Equiv.symm_symm] at this
      rw [this]; ext i j; simp [Matrix.one_apply]⟩

lemma pw_conj_diagonal {A : Type} [CommRing A] (τ : Equiv.Perm (Fin n)) (d : Fin n → A) :
    ((pw τ : GL (Fin n) A).val * Matrix.diagonal d * (pw τ : GL (Fin n) A)⁻¹.val) = Matrix.diagonal (d ∘ τ) := by
  show (1 : Matrix (Fin n) (Fin n) A).submatrix τ id * Matrix.diagonal d *
    (1 : Matrix (Fin n) (Fin n) A).submatrix τ.symm id = _
  rw [sub_mul', mul_sub']
  ext i j
  simp [Matrix.diagonal_apply]

lemma perm_form {A : Type} [CommRing A] {S : Set G} {ρ : G → GL (Fin n) A} {Y : GL (Fin n) A} {d : Fin n → G → A}
    (τ : Equiv.Perm (Fin n)) (h : ∀ x ∈ S, (Y * ρ x * Y⁻¹).val = Matrix.diagonal fun i => d i x) :
    ∃ Y' : GL (Fin n) A, ∀ x ∈ S, (Y' * ρ x * Y'⁻¹).val = Matrix.diagonal fun i => d (τ i) x := by
  refine ⟨pw τ * Y, fun x hx => ?_⟩
  have := pw_conj_diagonal (A := A) τ (fun i => d i x)
  have e : (pw τ * Y * ρ x * (pw τ * Y)⁻¹ : GL (Fin n) A) = pw τ * (Y * ρ x * Y⁻¹) * (pw τ)⁻¹ := by group
  rw [e, Units.val_mul, Units.val_mul, h x hx, this]
  rfl

variable {l : ℕ} [Fact l.Prime]

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

def rho (γ : Qb) (x : G) : Qb := γ / x γ

variable {P : Ideal Zb} {N n u : ℕ}

lemma root_fix (hP : P.IsMaximal) (N0 : 0 < N) (hN : (N : Zb) ∉ P) {z : Qb} (hz : z ^ N = 1) {g : G}
    (hg : g ∈ Ine P) : g z = z := by
  obtain ⟨y, rfl, hy⟩ := LarsenPink.root_int N0 hz
  have := hP.isPrime
  exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ hN hy hg)

section rho
variable {γ c : Qb} (N0 : 0 < N) (hγ : γ ^ N = c) (c0 : c ≠ 0)
include N0 hγ c0

lemma gam_ne : γ ≠ 0 := fun e => c0 (by rw [← hγ, e, zero_pow N0.ne'])

lemma rho_pow {x : G} (hx : x c = c) : rho γ x ^ N = 1 := by
  have γ0 := gam_ne N0 hγ c0
  rw [rho, div_pow, ← map_pow, hγ, hx, div_self c0]

lemma rho_ne {x : G} : rho γ x ≠ 0 := by
  have γ0 := gam_ne N0 hγ c0
  exact div_ne_zero γ0 (fun e => γ0 (by simpa using e))

lemma act_eq {x : G} : x γ = (rho γ x)⁻¹ * γ := by
  have γ0 := gam_ne N0 hγ c0
  have : x γ ≠ 0 := fun e => γ0 (by simpa using e)
  rw [rho]; field_simp

lemma rho_mul (hP : P.IsMaximal) (hN : (N : Zb) ∉ P) {a b : G} (ha : a ∈ Ine P) (ac : a c = c) (bc : b c = c) :
    rho γ (a * b) = rho γ a * rho γ b := by
  have γ0 := gam_ne N0 hγ c0
  have h1 := act_eq N0 hγ c0 (x := a)
  have h2 := act_eq N0 hγ c0 (x := b)
  have h3 : a (rho γ b)⁻¹ = (rho γ b)⁻¹ :=
    root_fix hP N0 hN (by rw [inv_pow, rho_pow N0 hγ c0 bc, inv_one]) ha
  have e : (a * b) γ = ((rho γ a)⁻¹ * (rho γ b)⁻¹) * γ := by
    rw [AlgEquiv.mul_apply, h2, map_mul, h3, h1]; ring
  have r1 := rho_ne N0 hγ c0 (x := a)
  have r2 := rho_ne N0 hγ c0 (x := b)
  rw [rho, e]
  field_simp

end rho

lemma pow_val_mul {M : Type} [Monoid M] [NeZero N] {x : M} (h : x ^ N = 1) (a b : ZMod N) :
    (x ^ a.val) ^ b.val = x ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul, pow_eq_pow_mod _ h]

lemma map_range_fin {α : Type} (n : ℕ) (f : ℕ → α) :
    (Multiset.range n).map f = Finset.univ.val.map fun i : Fin n => f i.val := by
  have : (Multiset.range n) = ((List.finRange n).map fun i : Fin n => i.val : List ℕ) := by
    rw [List.map_coe_finRange_eq_range]; rfl
  rw [this, Multiset.map_coe, List.map_map]
  rfl

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} {P : Ideal Zb} {L : Fld}

lemma fermat_V0_inertia_eq_V0_one (F : Fam N n u l j J) (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hN : (N : Zb) ∉ P) (N0 : 0 < N) {x : G} (hx : x ∈ Ine P ⊓ Gal L) {z : Qb}
    (hz : z ^ N = 1) : F.V0 x z = F.V0 1 z := by
  have xK : x ∈ Gal (K0 N n u) := Gal_anti hK hx.2
  have e := F.v0mul 1 x z 1 (one_mem _) xK hz (one_pow _)
  have g : Good N P 1 0 (Ideal.Quotient.mk P 1) (Ideal.Quotient.mk P 0) :=
    ⟨1, 0, by simp, by simp, fun c => hP.ne_top ((Ideal.eq_top_iff_one _).2 c), fun c => hP.ne_top
      ((Ideal.eq_top_iff_one _).2 (by
        have := P.neg_mem c
        simpa [zero_pow N0.ne'] using this)), rfl, rfl⟩
  have u1 : F.R 1 0 x = 1 := F.unr L 1 0 P _ _ fd hK (one_mem _) (zero_mem _) hP hl hN g x hx
  rw [F.v0R x xK, u1] at e
  simpa using e

theorem fam_diag (F : Fam N n u l j J) (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) (N0 : 0 < N)
    {c γ : Qb} (cL : c ∈ L) (c0 : c ≠ 0) (hγ : γ ^ N = c) : ∃ X : GL (Fin n) (Ol l), ∀ P : Ideal Zb, P.IsMaximal →
      (l : Zb) ∉ P → (N : Zb) ∉ P → ∀ x ∈ Ine P ⊓ Gal L, F.R c 0 x = X * F.V0 1 (rho γ x) * X⁻¹ := by
  obtain ⟨X, hX⟩ := F.v0c L c γ fd hK cL hγ c0
  refine ⟨X, fun P hP hl hN x hx => ?_⟩
  rw [hX x hx.2]
  have := fermat_V0_inertia_eq_V0_one F fd hK hP hl hN N0 hx (rho_pow N0 hγ c0 (mem_Gal.1 hx.2 _ cL))
  simp only [rho] at this ⊢
  rw [this]

end PolarisedTypeConjugation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedTypeConjugation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N n u l p : ℕ} [Fact l.Prime] {P : Ideal Zb} {L : Fld}

lemma prime_in (hP : P.IsMaximal) (m : ℕ) : m ≠ 0 → (m : Zb) ∈ P → ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ (q : Zb) ∈ P := by
  induction m using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ h; exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h)) hP.ne_top
  | prime q hq => intro _ h; exact ⟨q, hq, dvd_rfl, h⟩
  | mul a b ha hb =>
    intro h0 h
    have a0 : a ≠ 0 := fun e => h0 (by simp [e])
    have b0 : b ≠ 0 := fun e => h0 (by simp [e])
    rw [Nat.cast_mul] at h
    rcases hP.isPrime.mem_or_mem h with h | h
    · obtain ⟨q, q1, q2, q3⟩ := ha a0 h
      exact ⟨q, q1, q2.mul_right _, q3⟩
    · obtain ⟨q, q1, q2, q3⟩ := hb b0 h
      exact ⟨q, q1, q2.mul_left _, q3⟩

lemma almost_unit {k : Fld} [NumberField k] (c : 𝓞 k) (c0 : c ≠ 0) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → UnitAt P ((c : k) : Qb) := by
  set m := Ideal.absNorm (Ideal.span {c}) with hm
  have m0 : m ≠ 0 := fun e => c0 (Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 e))
  have mem : (m : 𝓞 k) ∈ Ideal.span {c} := Ideal.absNorm_mem _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 mem
  refine ⟨m.primeFactors, fun P hP hO => ?_⟩
  let cz : Zb := algebraMap (𝓞 k) Zb c
  have cv : (cz : Qb) = ((c : k) : Qb) := rfl
  have cn : cz ∉ P := fun h => by
    have e : (m : Zb) = algebraMap (𝓞 k) Zb d * cz := by
      rw [← map_mul, hd, map_natCast]
    have : (m : Zb) ∈ P := e ▸ P.mul_mem_left _ h
    obtain ⟨q, q1, q2, q3⟩ := prime_in hP m m0 this
    exact hO q (Nat.mem_primeFactors.2 ⟨q1, q2, m0⟩) q1 q3
  have c1 : ((c : k) : Qb) ≠ 0 := fun e => c0 (by
    have : (c : k) = 0 := Subtype.ext e
    exact_mod_cast this)
  exact ⟨c1, ⟨cz, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp [cv]⟩,
    ⟨1, cz, cn, by rw [cv]; simp [c1]⟩⟩

end PolarisedTypeConjugation
end DworkFamily
end
end
