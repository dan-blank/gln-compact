import Mathlib
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.Statements.EllipticCurves.ConductorFunctionalEquation
import Functoriality.SmallRank.EllipticCurves.Conductor.Statement
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
import Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
section
open scoped Matrix Classical
noncomputable section
namespace TotallyRealModularity.EllipticConductor.FixedSubspaceFiniteness.ArtinConductorInduction
section lin
variable {F : Type} [Field F]
def commonFixedVectors {ι : Type} (B : ι → Matrix (Fin 2) (Fin 2) F) : Submodule F (Fin 2 → F) where
  carrier := {v | ∀ s, B s *ᵥ v = v}
  add_mem' := fun ha hb s => by rw [Matrix.mulVec_add, ha s, hb s]
  zero_mem' := fun s => by simp
  smul_mem' := fun c v hv s => by rw [Matrix.mulVec_smul, hv s]
def repOf {Γ : Type} [Group Γ] (R : Γ →* GL (Fin 2) F) : Representation F Γ (Fin 2 → F) where
  toFun g := Matrix.toLin' (R g).val
  map_one' := by simp; rfl
  map_mul' a b := by simp [Matrix.toLin'_mul]; rfl
theorem inv_eq {Γ : Type} [Group Γ] (R : Γ →* GL (Fin 2) F) :
    (repOf R).invariants = commonFixedVectors fun g => (R g).val := by
  ext v
  simp only [Representation.mem_invariants]
  rfl
theorem fin_le {ι : Type} (B : ι → Matrix (Fin 2) (Fin 2) F) : Module.finrank F (commonFixedVectors B) ≤ 2 := by
  simpa using Submodule.finrank_le (commonFixedVectors B)
theorem sum_trace {Γ : Type} [Group Γ] [Fintype Γ] (R : Γ →* GL (Fin 2) F)
    (h : (Fintype.card Γ : F) ≠ 0) :
    ∑ g, (R g).val.trace = Fintype.card Γ * Module.finrank F (commonFixedVectors fun g => (R g).val) := by
  let _ : Invertible (Fintype.card Γ : F) := invertibleOfNonzero h
  have e := (Representation.isProj_averageMap (repOf R)).trace
  rw [inv_eq] at e
  rw [← e]
  have : LinearMap.trace F _ (repOf R).averageMap = (Fintype.card Γ : F)⁻¹ * ∑ g, (R g).val.trace := by
    simp [GroupAlgebra.average, _root_.map_sum, repOf, Finset.mul_sum]
  rw [this, mul_inv_cancel_left₀ h]
theorem triv_of_trace {T : Type} [Group T] (R : T →* GL (Fin 2) ℂ) (U : Subgroup T) [U.FiniteIndex]
    (hU : ∀ u ∈ U, R u = 1) (ht : ∀ t, (R t).val.trace = 2) (t : T) : R t = 1 := by
  have hle : U ≤ R.ker := fun u hu => (MonoidHom.mem_ker).2 (hU u hu)
  have : R.ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
  have : Finite R.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange R).toEquiv
  let _ := Fintype.ofFinite R.range
  have hc : (Fintype.card R.range : ℂ) ≠ 0 := by simp
  have e := sum_trace (R.range.subtype) hc
  have s : ∑ g : R.range, ((R.range.subtype g).val.trace) = Fintype.card R.range * 2 := by
    have h2 : ∀ g : R.range, (R.range.subtype g).val.trace = 2 := by
      rintro ⟨_, t, rfl⟩
      exact ht t
    simp only [h2]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [s] at e
  have hr : Module.finrank ℂ (commonFixedVectors fun g : R.range => (R.range.subtype g).val) = 2 := by
    exact_mod_cast (mul_left_cancel₀ hc e).symm
  have top := Submodule.eq_top_of_finrank_eq (by simpa using hr :
    Module.finrank ℂ (commonFixedVectors fun g : R.range => (R.range.subtype g).val) = Module.finrank ℂ (Fin 2 → ℂ))
  have m : ∀ v, (R t).val *ᵥ v = v := fun v =>
    (top ▸ Submodule.mem_top : v ∈ commonFixedVectors fun g : R.range => (R.range.subtype g).val) ⟨R t, t, rfl⟩
  exact Units.ext (Matrix.mulVec_injective (by funext v; simp [m v]))
end lin
theorem core {l : ℕ} [Fact l.Prime] (hl : 2 < l) {Γ : Type} [Group Γ] [Fintype Γ] (Rc : Γ →* GL (Fin 2) ℂ)
    (Rl : Γ →* GL (Fin 2) (ZMod l)) (t : Γ → ℤ_[l]) (c : ℤ_[l] →+* ℂ) (hc : Function.Injective c)
    (h1 : ∀ a, c (t a) = (Rc a⁻¹).val.trace) (h2 : ∀ a, PadicInt.toZMod (t a) = (Rl a).val.trace)
    (hcop : (Fintype.card Γ : ZMod l) ≠ 0) :
    ∑ a, (Rc a).val.trace = Fintype.card Γ * Module.finrank (ZMod l) (commonFixedVectors fun a => (Rl a).val) := by
  have hC : (Fintype.card Γ : ℂ) ≠ 0 := by simp
  have A := sum_trace Rc hC
  have D := sum_trace Rl hcop
  set r := Module.finrank ℂ (commonFixedVectors fun g => (Rc g).val)
  set d := Module.finrank (ZMod l) (commonFixedVectors fun a => (Rl a).val)
  have B : c (∑ a, t a) = ∑ a, (Rc a).val.trace := by
    rw [map_sum, ← Equiv.sum_comp (Equiv.inv Γ) fun a => (Rc a).val.trace]
    exact Finset.sum_congr rfl fun a _ => h1 a
  have C : ∑ a, t a = ((Fintype.card Γ * r : ℕ) : ℤ_[l]) := hc (by rw [B, A]; simp)
  have E : ((Fintype.card Γ * r : ℕ) : ZMod l) = Fintype.card Γ * d := by
    rw [← D, ← map_natCast (PadicInt.toZMod (p := l)), ← C, map_sum]
    exact Finset.sum_congr rfl fun a _ => h2 a
  have F : (r : ZMod l) = d := by
    push_cast at E
    exact mul_left_cancel₀ hcop E
  have hr : r ≤ 2 := fin_le _
  have hd : d ≤ 2 := fin_le _
  have G : r = d := by
    have := (ZMod.natCast_eq_natCast_iff' r d l).1 F
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  rw [A, G]
section tor
variable {A : Type} [AddCommGroup A] {l : ℕ} [Fact l.Prime]
theorem red_int {Q : A} (h : l • Q = 0) (z : ℤ) : z • Q = (z : ZMod l).val • Q := by
  have : ((z - ((z : ZMod l).val : ℤ) : ℤ) : ZMod l) = 0 := by simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 this
  have e : z = ((z : ZMod l).val : ℤ) + l * k := by omega
  conv_lhs => rw [e]
  rw [add_smul, mul_smul, natCast_zsmul, smul_comm, natCast_zsmul, h]
  simp
theorem red_nat {Q : A} (h : l • Q = 0) (m : ℕ) : m • Q = (m : ZMod l).val • Q := by
  have := red_int h (m : ℤ)
  simpa using this
def pointOfCoordinates (e : Fin 2 → A) (c : Fin 2 → ZMod l) : A := ∑ i, (c i).val • e i
theorem tor_phi {e : Fin 2 → A} (h0 : ∀ i, l • e i = 0) (c : Fin 2 → ZMod l) : l • pointOfCoordinates e c = 0 := by
  simp only [pointOfCoordinates, Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, h0, smul_zero]
theorem phi_inj {e : Fin 2 → A} (hf : ∀ c : Fin 2 → ℤ, ∑ i, c i • e i = 0 → ∀ i, (l : ℤ) ∣ c i) {c c' : Fin 2 → ZMod l}
    (h : pointOfCoordinates e c = pointOfCoordinates e c') : c = c' := by
  funext i
  have := hf (fun i => ((c i).val : ℤ) - (c' i).val) (by
    simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
    exact sub_eq_zero.2 h) i
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 this
  simpa [sub_eq_zero] using this
theorem phi_mul {e : Fin 2 → A} (h0 : ∀ i, l • e i = 0) (f : A →+ A) (B : Matrix (Fin 2) (Fin 2) (ZMod l))
    (hB : ∀ j, f (e j) = ∑ i, (B i j).val • e i) (c : Fin 2 → ZMod l) : f (pointOfCoordinates e c) = pointOfCoordinates e (B *ᵥ c) := by
  simp only [pointOfCoordinates, map_sum, map_nsmul, hB, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  rw [red_nat (h0 i)]
  congr 2
  simp [Matrix.mulVec, dotProduct, mul_comm]
theorem tor_card (e : Fin 2 → A) (h0 : ∀ i, l • e i = 0)
    (hs : ∀ P : A, l • P = 0 → ∃ c : Fin 2 → ℤ, P = ∑ i, c i • e i)
    (hf : ∀ c : Fin 2 → ℤ, ∑ i, c i • e i = 0 → ∀ i, (l : ℤ) ∣ c i) {ι : Type} (f : ι → A →+ A)
    (B : ι → Matrix (Fin 2) (Fin 2) (ZMod l)) (hB : ∀ s j, f s (e j) = ∑ i, (B s i j).val • e i) :
    Nat.card {Q : A // l • Q = 0 ∧ ∀ s, f s Q = Q} = l ^ Module.finrank (ZMod l) (commonFixedVectors B) := by
  let Φ : commonFixedVectors B → {Q : A // l • Q = 0 ∧ ∀ s, f s Q = Q} := fun v =>
    ⟨pointOfCoordinates e v.1, tor_phi h0 _, fun s => by rw [phi_mul h0 _ _ (hB s), v.2 s]⟩
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun a b h => Subtype.ext (phi_inj hf (congrArg Subtype.val h)), fun ⟨Q, hQ, hQ'⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := hs Q hQ
    have e1 : ∑ i, c i • e i = pointOfCoordinates e fun i => (c i : ZMod l) :=
      Finset.sum_congr rfl fun i _ => red_int (h0 i) _
    rw [e1] at hQ'
    refine ⟨⟨fun i => (c i : ZMod l), fun s => ?_⟩, Subtype.ext e1.symm⟩
    exact phi_inj hf (by rw [← phi_mul h0 _ _ (hB s), hQ'])
  rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), Module.natCard_eq_pow_finrank (K := ZMod l), Nat.card_zmod]
end tor
section asm
variable {I : Type} [Group I] (J : Subgroup I) [J.Normal] [Finite (I ⧸ J)]
theorem out_mem (H : Subgroup I) (hJH : J ≤ H) (a : I ⧸ J) :
    a ∈ H.map (QuotientGroup.mk' J) ↔ a.out ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    have e : (h : I ⧸ J) = ((h : I ⧸ J).out : I) := (QuotientGroup.out_eq' _).symm
    have := QuotientGroup.eq.1 e
    have m := H.mul_mem hh (hJH this)
    simpa using m
  · exact fun h => ⟨_, h, QuotientGroup.out_eq' a⟩
theorem assemble {l p : ℕ} [Fact l.Prime] [Fact p.Prime] (hl : 2 < l) (hpl : p ≠ l) (Rc0 : I →* GL (Fin 2) ℂ)
    (Rl0 : I →* GL (Fin 2) (ZMod l)) (t0 : I → ℤ_[l]) (c : ℤ_[l] →+* ℂ) (hc : Function.Injective c)
    (h1 : ∀ g, c (t0 g) = (Rc0 g⁻¹).val.trace) (h2 : ∀ g, PadicInt.toZMod (t0 g) = (Rl0 g).val.trace)
    (hJc : ∀ g ∈ J, Rc0 g = 1) (hJl : ∀ g ∈ J, Rl0 g = 1) (H : Subgroup I) (hJH : J ≤ H)
    (n : ℕ) (hp : ∀ h ∈ H, h ^ p ^ n ∈ J) :
    ∑ᶠ a ∈ {a : I ⧸ J | a.out ∈ H}, (Rc0 a.out).val.trace = Nat.card {a : I ⧸ J | a.out ∈ H} *
      Module.finrank (ZMod l) (commonFixedVectors fun h : H => (Rl0 h).val) := by
  let _ := Fintype.ofFinite (I ⧸ J)
  set Ab := H.map (QuotientGroup.mk' J) with hA
  have hS : {a : I ⧸ J | a.out ∈ H} = (Ab : Set (I ⧸ J)) := by
    ext a; exact (out_mem J H hJH a).symm
  let Rc := QuotientGroup.lift J Rc0 hJc
  let Rl := QuotientGroup.lift J Rl0 hJl
  have eC : ∀ a : I ⧸ J, Rc a = Rc0 a.out := fun a => by
    conv_lhs => rw [← QuotientGroup.out_eq' a]
    rfl
  have eL : ∀ g : I, Rl (g : I ⧸ J) = Rl0 g := fun _ => rfl
  have eL' : ∀ a : I ⧸ J, Rl a = Rl0 a.out := fun a => by
    conv_lhs => rw [← QuotientGroup.out_eq' a]
    rfl
  have : Fintype Ab := Fintype.ofFinite _
  have pg : IsPGroup p Ab := fun ⟨a, ha⟩ => ⟨n, by
    obtain ⟨h, hh, rfl⟩ := ha
    apply Subtype.ext
    show ((QuotientGroup.mk' J h) ^ p ^ n : I ⧸ J) = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (hp h hh)⟩
  have hcop : (Fintype.card Ab : ZMod l) ≠ 0 := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 pg
    rw [Fintype.card_eq_nat_card, hm]
    push_cast
    refine pow_ne_zero _ fun h => hpl ?_
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out) (Fact.out)).1 ((ZMod.natCast_eq_zero_iff _ _).1 h)).symm
  have K := core hl (Rc.comp Ab.subtype) (Rl.comp Ab.subtype) (fun a => t0 a.1.out) c hc
    (fun a => by rw [h1, MonoidHom.comp_apply, map_inv, Subgroup.subtype_apply, InvMemClass.coe_inv, map_inv, eC])
    (fun a => by rw [h2, MonoidHom.comp_apply, Subgroup.subtype_apply, eL']) hcop
  have eF : commonFixedVectors (fun a : Ab => ((Rl.comp Ab.subtype) a).val) = commonFixedVectors fun h : H => (Rl0 h).val := by
    ext v
    constructor
    · intro hv h
      exact hv ⟨_, h.1, h.2, rfl⟩
    · rintro hv ⟨_, h, hh, rfl⟩
      exact hv ⟨h, hh⟩
  rw [eF] at K
  rw [hS, ← finsum_set_coe_eq_finsum_mem]
  show ∑ᶠ j : Ab, _ = (Nat.card Ab : ℂ) * _
  rw [finsum_eq_sum_of_fintype, ← Fintype.card_eq_nat_card]
  simpa [eC] using K
end asm
end TotallyRealModularity.EllipticConductor.FixedSubspaceFiniteness.ArtinConductorInduction
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh induceCharacter chQ nrm deligneEpsilon psi sd nPsi cond ptV subgroupExtendByZero₃ chP IsUnramifiedIrreducible GoodPsi)
open AutomorphicRepresentationsGL (Cusp Hecke)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity.EllipticConductor
def InRam (N : Fld) (P : Ideal Zb) (i : ℕ) (g : G) : Prop :=
  ∀ z : 𝓞 N, ∃ y ∈ (P.under (𝓞 N)) ^ (i + 1), ((y : N) : Qb) = g ((z : N) : Qb) - ((z : N) : Qb)
def iOf (N : Fld) (P : Ideal Zb) (g : G) : ℕ := Nat.card {i : ℕ | InRam N P i g}
abbrev InertiaQuotientGroup (x : Pt) (N : Fld) : Type := LocalInertiaGroup x.k x.P ⧸ (Gal N).subgroupOf (LocalInertiaGroup x.k x.P)
def dSum (x : Pt) (N : Fld) : ℕ := ∑ᶠ g : InertiaQuotientGroup x N, iOf N x.P g.out
def artin (x : Pt) (N : Fld) (θ : G → ℂ) : ℂ :=
  (∑ᶠ g : InertiaQuotientGroup x N, (iOf N x.P g.out : ℂ) * (θ 1 - θ g.out)) / Nat.card (InertiaQuotientGroup x N)
def Lev (x : Pt) (N : Fld) : Prop := FiniteDimensional ℚ N ∧ GalOver x.k N
def Fac (x : Pt) (N : Fld) (θ : G → ℂ) : Prop := ∀ g ∈ LocalInertiaGroup x.k x.P, ∀ h ∈ LocalInertiaGroup x.k x.P ⊓ Gal N, θ (g * h) = θ g
def HasEpsilonExponent₄ (x : Pt) (θ : G → ℂ) (m : ℝ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ,
  deligneEpsilon x (psi x) (sd x (psi x)) (θ * nrm x.k x.P s) = c * (x.q : ℂ) ^ (-((m : ℂ) * s))
structure EpsilonExponentProperties : Prop where
  uniq : ∀ x θ m m', HasEpsilonExponent₄ x θ m → HasEpsilonExponent₄ x θ m' → m = m'
  add : ∀ (x : Pt) n n' θ θ' m m', IsCh x.k x.P n θ → IsCh x.k x.P n' θ' → HasEpsilonExponent₄ x θ m → HasEpsilonExponent₄ x θ' m' → HasEpsilonExponent₄ x (θ + θ') (m + m')
  exi : ∀ (x : Pt) n θ, IsCh x.k x.P n θ → ∃ m, HasEpsilonExponent₄ x θ m
  twist : ∀ (x : Pt) θ m z, HasEpsilonExponent₄ x θ m → HasEpsilonExponent₄ x (θ * nrm x.k x.P z) m
  ind : ∀ (x y : Pt) n θ m (f : ℕ), x.IsLocalExtension y → y.q = x.q ^ f → IsCh y.k y.P n θ → HasEpsilonExponent₄ y θ m → HasEpsilonExponent₄ x (induceCharacter x.W y.W θ) (f * m)
  one : ∀ (x : Pt) (χ : x.Kˣ →* ℂˣ), Continuous χ → HasEpsilonExponent₄ x (chQ x χ) ((cond x χ : ℝ) + (nPsi x (psi x) : ℝ))
structure RamificationGroupProperties : Prop where
  grp : ∀ x N i, Lev x N → ∃ H : Subgroup G, (∀ g, g ∈ H ↔ g ∈ LocalInertiaGroup x.k x.P ∧ InRam N x.P i g) ∧ LocalInertiaGroup x.k x.P ⊓ Gal N ≤ H ∧
    ∀ d ∈ x.D, ∀ g ∈ H, d * g * d⁻¹ ∈ H
  zero : ∀ x N, Lev x N → ∀ g ∈ LocalInertiaGroup x.k x.P, InRam N x.P 0 g
  mono : ∀ N P i j g, i ≤ j → InRam N P j g → InRam N P i g
  fin : ∀ x N, Lev x N → ∃ b, ∀ g ∈ LocalInertiaGroup x.k x.P, InRam N x.P b g → g ∈ Gal N
  unif : ∀ (x : Pt) (N : Fld) (i : ℕ) (π : 𝓞 N), Lev x N → π ∈ x.P.under (𝓞 N) → π ∉ (x.P.under (𝓞 N)) ^ 2 → ∀ g ∈ LocalInertiaGroup x.k x.P,
    (InRam N x.P i g ↔ ∃ y ∈ (x.P.under (𝓞 N)) ^ (i + 1), ((y : N) : Qb) = g ((π : N) : Qb) - ((π : N) : Qb))
  pGroup₂ : ∀ x N (p : ℕ), Lev x N → p.Prime → (p : Zb) ∈ x.P → ∃ c : ℕ, ∀ g ∈ LocalInertiaGroup x.k x.P, InRam N x.P 1 g → g ^ p ^ c ∈ Gal N
  sum : ∀ x N θ, Lev x N → Fac x N θ → artin x N θ = ∑ᶠ i : ℕ,
    (∑ᶠ g ∈ {g : InertiaQuotientGroup x N | InRam N x.P i g.out}, (θ 1 - θ g.out)) / Nat.card (InertiaQuotientGroup x N)
def Hilb : Prop := ∀ x z : Pt, x.IsLocalExtension z → GalOver x.k z.k →
  nPsi z (psi z) = Nat.card (InertiaQuotientGroup x z.k) * nPsi x (psi x) + dSum x z.k
def Quot : Prop := ∀ (x : Pt) (N N' : Fld) θ, Lev x N → Lev x N' → N ≤ N' → Fac x N θ → artin x N' θ = artin x N θ
def QuotOf : Prop := RamificationGroupProperties → Quot
def HilbOf : Prop := RamificationGroupProperties → Hilb
def ArtinConductorInduction₂ : Prop := ∀ (x y : Pt) (N : Fld) n θ (f : ℕ), x.IsLocalExtension y → y.k ≤ N → Lev x N → y.q = x.q ^ f → IsCh y.k y.P n θ →
  Fac y N θ → Fac x N (induceCharacter x.W y.W θ) ∧ artin x N (induceCharacter x.W y.W θ) + (n * y.W.relIndex x.W : ℕ) * (nPsi x (psi x) : ℂ) =
    f * (artin y N θ + n * (nPsi y (psi y) : ℂ))
def AIndOf : Prop := RamificationGroupProperties → Hilb → ArtinConductorInduction₂
def Chr : Prop := ∀ (x : Pt) (N : Fld) (χ : x.Kˣ →* ℂˣ), Lev x N → Continuous χ → Fac x N (chQ x χ) →
  artin x N (chQ x χ) = cond x χ
def ChrOf : Prop := EpsilonExponentProperties → RamificationGroupProperties → Quot → ArtinConductorInduction₂ → Chr
def EpsilonExponentArtinConductor : Prop := ∀ (x : Pt) (N : Fld) n θ, Lev x N → IsCh x.k x.P n θ → Fac x N θ →
  ∃ a : ℤ, artin x N θ = a ∧ HasEpsilonExponent₄ x θ ((a : ℝ) + n * (nPsi x (psi x) : ℝ))
def ArtinEpsilonExponentImplication : Prop := EpsilonExponentProperties → Quot → ArtinConductorInduction₂ → Chr → EpsilonExponentArtinConductor
def torsionSwanConductor (x : Pt) (N : Fld) (W : WeierstrassCurve Qb) (l : ℕ) : ℚ := ∑ᶠ i : ℕ,
  (Nat.card {g : InertiaQuotientGroup x N | InRam N x.P (i + 1) g.out} : ℚ) / Nat.card (InertiaQuotientGroup x N) *
    (2 - Nat.log l (Nat.card {Q : EllipticTateModule.Pt W | l • Q = 0 ∧ ∀ g ∈ LocalInertiaGroup x.k x.P, InRam N x.P (i + 1) g → EllipticTateModule.act W g Q = Q}))
def AdditivePlaceParameterProperty : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic] (π : Cusp k (Fin 2)),
  Match W π → ∀ v, (minEq W v).HasAdditiveReduction (v.adicCompletionIntegers k) → ∃ θ, IsCh k (ptV k v).P 2 θ ∧
    (∀ m, HasEpsilonExponent₄ (ptV k v) θ m → HasEpsilonExponent₂ π v m) ∧
    (∀ N, Lev (ptV k v) N → Fac (ptV k v) N θ → ∑ᶠ g : InertiaQuotientGroup (ptV k v) N, θ g.out = 0) ∧
    ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ), l ≠ 2 → (l : Zb) ∉ (ptV k v).P →
      EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e ρ → (∀ g ∈ LocalInertiaGroup k (ptV k v).P, θ g = ι (gen (EllipticTateModule.du ρ) g).val.trace) ∧
      ∀ N, EllipticTateModule.tf k (W.map (algebraMap k Qb)) l ≤ N → Fac (ptV k v) N θ
def Cnt : Prop := ∀ (x : Pt) (N : Fld) (W : WeierstrassCurve Qb) (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ) θ,
  Lev x N → l ≠ 2 → (l : Zb) ∉ x.P → EllipticTateModule.IsEllipticCurveOver x.k W → EllipticTateModule.Tate x.k W e ρ → EllipticTateModule.tf x.k W l ≤ N → IsCh x.k x.P 2 θ → Fac x N θ →
  (∀ g ∈ LocalInertiaGroup x.k x.P, θ g = ι (gen (EllipticTateModule.du ρ) g).val.trace) → ∑ᶠ g : InertiaQuotientGroup x N, θ g.out = 0 →
  artin x N θ = ((2 + torsionSwanConductor x N W l : ℚ) : ℂ) ∧ 0 ≤ torsionSwanConductor x N W l
def CntOf : Prop := RamificationGroupProperties → Cnt
def SwanConductorTransport : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : Fld) [NumberField k] (σ : k ≃+* F) (W : WeierstrassCurve F)
  [W.IsElliptic] (v : Pl F) (l : ℕ) (L : Type) [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (P : Ideal (𝓞 L)),
  l.Prime → P.IsPrime → P.LiesOver v.asIdeal → Nat.card (torFix W L l ∅) = l ^ 2 →
  ∃ N : Fld, Lev (ptV k (AutomorphicRepresentationsGL.plE σ v)) N ∧ EllipticTateModule.tf k ((W.map (σ.symm : F →+* k)).map (algebraMap k Qb)) l ≤ N ∧
    swanConductorOfTorsionPoints W L P l = torsionSwanConductor (ptV k (AutomorphicRepresentationsGL.plE σ v)) N ((W.map (σ.symm : F →+* k)).map (algebraMap k Qb)) l
end TotallyRealModularity.EllipticConductor
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh induceCharacter chQ nrm deligneEpsilon psi sd nPsi cond ptV subgroupExtendByZero₃ chP IsUnramifiedIrreducible GoodPsi Mat ch restrictConjCharacter BoundedIrreducibleWeilCharacter dec)
open WeilDeligneTheory (isWeilCharacter_iff)
noncomputable section
namespace TotallyRealModularity.EllipticConductor.ArtinExponentAdditivity
variable {x y : Pt} {N : Fld} {n k : ℕ} {θ θ' : G → ℂ}
theorem finiteInQ (h : Lev x N) : Finite (InertiaQuotientGroup x N) := by
  have := h.1
  have := WeilDeligneTheory.gal_fi h.1
  exact Subgroup.finite_quotient_of_finiteIndex
def artinLin (x : Pt) (N : Fld) (h : Lev x N) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun := artin x N
  map_add' a b := by
    have := finiteInQ h
    have : Fintype (InertiaQuotientGroup x N) := Fintype.ofFinite _
    simp only [artin, finsum_eq_sum_of_fintype, ← add_div, ← Finset.sum_add_distrib, Pi.add_apply]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' c a := by
    have := finiteInQ h
    have : Fintype (InertiaQuotientGroup x N) := Fintype.ofFinite _
    simp only [artin, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem artin_add (h : Lev x N) : artin x N (θ + θ') = artin x N θ + artin x N θ' := (artinLin x N h).map_add θ θ'
theorem artin_zero (h : Lev x N) : artin x N 0 = 0 := (artinLin x N h).map_zero
theorem artin_congr (h : ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = θ' g) : artin x N θ = artin x N θ' := by
  simp only [artin, h 1 (one_mem _)]
  congr 1
  exact finsum_congr fun g => by rw [h _ g.out.2]
def HasStableArtinConductor (x : Pt) (θ : G → ℂ) (a : ℤ) : Prop :=
  ∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧ ∀ N, Lev x N → N₀ ≤ N → artin x N θ = a
def HasIntegralConductorExponent (x : Pt) (θ : G → ℂ) (n : ℕ) : Prop :=
  IsCh x.k x.P n θ ∧ ∃ a : ℤ, HasStableArtinConductor x θ a ∧ HasEpsilonExponent₄ x θ ((a : ℝ) + n * (nPsi x (psi x) : ℝ))
theorem dim_eq (h : IsCh x.k x.P n θ) (h' : IsCh x.k x.P k θ) : n = k := by
  have := (isWeilCharacter_iff.1 h).one
  have := (isWeilCharacter_iff.1 h').one
  exact_mod_cast (‹θ 1 = n›).symm.trans ‹θ 1 = k›
theorem isCharacter_add₃ (h : IsCh x.k x.P n θ) (h' : IsCh x.k x.P k θ') : IsCh x.k x.P (n + k) (θ + θ') :=
  isWeilCharacter_iff.2 ((isWeilCharacter_iff.1 h).add (isWeilCharacter_iff.1 h'))
theorem HasStableArtinConductor.add {a b : ℤ} : HasStableArtinConductor x θ a → HasStableArtinConductor x θ' b → HasStableArtinConductor x (θ + θ') (a + b) :=
  fun ⟨A, fa, ha⟩ ⟨B, fb, hb⟩ => ⟨A ⊔ B, inferInstance, fun N l e => by
    rw [artin_add l, ha N l (le_sup_left.trans e), hb N l (le_sup_right.trans e)]; push_cast; rfl⟩
theorem HasIntegralConductorExponent.add (hE : EpsilonExponentProperties) : HasIntegralConductorExponent x θ n → HasIntegralConductorExponent x θ' k → HasIntegralConductorExponent x (θ + θ') (n + k) :=
  fun ⟨h, a, ha, ea⟩ ⟨h', b, hb, eb⟩ => ⟨isCharacter_add₃ h h', a + b, ha.add hb, by
    have := hE.add x n k θ θ' _ _ h h' ea eb
    convert this using 1
    push_cast; ring⟩
theorem HasIntegralConductorExponent.nsmul (hE : EpsilonExponentProperties) (z : HasIntegralConductorExponent x 0 0) (h : HasIntegralConductorExponent x θ n) (c : ℕ) : HasIntegralConductorExponent x (c • θ) (c * n) := by
  induction c with
  | zero => simpa using z
  | succ c ih =>
    rw [succ_nsmul, add_mul, one_mul]
    exact ih.add hE h
theorem nrm_one_on (z : ℂ) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) : nrm x.k x.P z g = 1 := WeilDeligneTheory.nrm_I LocalCoefficients.Loc.WeilGroupRankOne.weil x z hg
theorem HasIntegralConductorExponent.tw (hE : EpsilonExponentProperties) (z : ℂ) : HasIntegralConductorExponent x θ n → HasIntegralConductorExponent x (θ * nrm x.k x.P z) n :=
  fun ⟨h, a, ⟨N₀, f0, ha⟩, ea⟩ => ⟨(isWeilCharacter_iff.1 h).tw LocalCoefficients.Loc.WeilGroupRankOne.weil False.elim |>.isWeilCharacter₂, a, ⟨N₀, f0, fun N l e => by
    rw [← ha N l e]
    exact artin_congr fun g hg => by simp [nrm_one_on z hg]⟩, hE.twist x θ _ z ea⟩
theorem hasIntegralConductorExponent_zero (hE : EpsilonExponentProperties) : HasIntegralConductorExponent x 0 0 := by
  have h0 : IsCh x.k x.P 0 (0 : G → ℂ) := isWeilCharacter_iff.2 WeilDeligneTheory.IsSmoothCharacterBounded.zero
  obtain ⟨m, hm⟩ := hE.exi x 0 0 h0
  have h1 := hE.add x 0 0 0 0 m m h0 h0 hm hm
  rw [add_zero] at h1
  have h2 : m = 0 := by linarith [hE.uniq x 0 m (m + m) hm h1]
  refine ⟨h0, 0, ⟨⊥, inferInstance, fun N l _ => by simpa using artin_zero l⟩, by simpa [h2] using hm⟩
theorem HasIntegralConductorExponent.cancel (hE : EpsilonExponentProperties) (h : IsCh x.k x.P n θ) {θ' : G → ℂ} :
    HasIntegralConductorExponent x θ' k → HasIntegralConductorExponent x (θ + θ') (n + k) → HasIntegralConductorExponent x θ n := by
  rintro ⟨h', a, ⟨A, fa, ha⟩, ea⟩ ⟨-, b, ⟨B, fb, hb⟩, eb⟩
  obtain ⟨m, hm⟩ := hE.exi x n θ h
  have e1 := hE.uniq x _ _ _ (hE.add x n k θ θ' _ _ h h' hm ea) eb
  refine ⟨h, b - a, ⟨A ⊔ B, inferInstance, fun N l e => ?_⟩, ?_⟩
  · have := hb N l (le_sup_right.trans e)
    rw [artin_add l, ha N l (le_sup_left.trans e)] at this
    push_cast
    linear_combination this
  · convert hm using 1
    push_cast at e1 ⊢
    linarith
end TotallyRealModularity.EllipticConductor.ArtinExponentAdditivity
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh induceCharacter chQ nrm deligneEpsilon psi sd nPsi cond ptV subgroupExtendByZero₃ chP IsUnramifiedIrreducible GoodPsi Mat ch restrictConjCharacter BoundedIrreducibleWeilCharacter dec)
open WeilDeligneTheory (isWeilCharacter_iff)
noncomputable section
namespace TotallyRealModularity.EllipticConductor.ArtinExponentAdditivity
variable {x y : Pt} {N : Fld} {n k : ℕ} {θ θ' : G → ℂ}
theorem le_of_gal {A B : Fld} (h : Gal B ≤ Gal A) : A ≤ B :=
  fun z hz => mem_of_fixed fun _ hg => mem_Gal.1 (h hg) z hz
theorem fac_large (hθ : IsCh y.k y.P n θ) : ∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧ ∀ N, N₀ ≤ N → Fac y N θ := by
  obtain ⟨ρ, ⟨N₀, f0, h⟩, rfl⟩ := hθ
  refine ⟨N₀, f0, fun N e g hg t ht => ?_⟩
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have a := (W.le y).1 hg
  have b := (W.le y).1 ht.1
  have c : ρ ⟨t, b⟩ = 1 := h _ ht.1 (IntermediateField.fixingSubgroup_le e ht.2)
  have d : (⟨g * t, mul_mem a b⟩ : y.W) = ⟨g, a⟩ * ⟨t, b⟩ := rfl
  rw [ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (mul_mem a b), WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ a, d, map_mul, c, mul_one]
theorem hasIntegralConductorExponent_ind (hE : EpsilonExponentProperties) (hA : ArtinConductorInduction₂) (hC : Chr) (h : x.IsLocalExtension y) (hθ : IsCh y.k y.P 1 θ) :
    HasIntegralConductorExponent x (induceCharacter x.W y.W θ) (y.W.relIndex x.W) := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  obtain ⟨χ, hc, rfl⟩ := (LocalCoefficients.Loc.WeilGroupRankOne.rc.ch1 y θ).1 hθ
  obtain ⟨f, -, hq, -⟩ := (W.sub x y h).2
  obtain ⟨N₀, f0, hF⟩ := fac_large hθ
  have e2 := hE.ind x y 1 _ _ f h hq hθ (hE.one y χ hc)
  refine ⟨by simpa using ClassFieldsTheory.X.isCh_relIndex_mul_indC h hθ, f * (cond y χ + nPsi y (psi y)) - y.W.relIndex x.W * nPsi x (psi x),
    ⟨y.k ⊔ N₀, inferInstance, fun N l e => ?_⟩, ?_⟩
  · have l1 : y.k ≤ N := le_sup_left.trans e
    have k := hF N (le_sup_right.trans e)
    have k2 := (hA x y N 1 _ f h l1 l hq hθ k).2
    have ly : Lev y N := ⟨l.1, l1, fun g hg t ht => l.2.2 g (IntermediateField.fixingSubgroup_le h.1 hg) t ht⟩
    rw [hC y N χ ly hc k] at k2
    push_cast at k2 ⊢
    linear_combination k2
  · convert e2 using 1
    push_cast
    ring
theorem hasIntegralConductorExponent_rep (hE : EpsilonExponentProperties) (hA : ArtinConductorInduction₂) (hC : Chr) (x : Pt) (ρ : x.D →* Mat n ℂ) {N₀ : Fld}
    (h0 : FiniteDimensional ℚ N₀) (h : ∀ g : x.D, (g : G) ∈ Gal N₀ → ρ g = 1) : HasIntegralConductorExponent x (restrictConjCharacter x.W 1 (ch ρ)) n := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have hτ : IsCh x.k x.P n (restrictConjCharacter x.W 1 (ch ρ)) := by
    refine ⟨ρ.comp (Subgroup.inclusion (W.le x).2), ⟨N₀, h0, fun g _ b => h _ b⟩, funext fun g => ?_⟩
    by_cases hg : g ∈ x.W
    · rw [WeilDeligneTheory.restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, ch, ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ ((W.le x).2 hg), WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hg]; rfl
    · rw [WeilDeligneTheory.restrictConjCharacter_of_not_mem hg, ch, WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hg]
  obtain ⟨I, _, m, y, θ, k1, k2⟩ := WeilDeligneTheory.E.brauer_loc x ρ h0 h
  have z := hasIntegralConductorExponent_zero (x := x) hE
  have gi := fun i => hasIntegralConductorExponent_ind hE hA hC (k1 i).1 (k1 i).2
  have S : ∀ (c : I → ℕ) (s : Finset I), HasIntegralConductorExponent x (∑ i ∈ s, c i • induceCharacter x.W (y i).W (θ i))
      (∑ i ∈ s, c i * (y i).W.relIndex x.W) := fun c s => by
    induction s using Finset.induction_on with
    | empty => simpa using z
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (HasIntegralConductorExponent.nsmul hE z (gi i) (c i)).add hE ih
  have hP := S (fun i => (m i).toNat) Finset.univ
  have hQ := S (fun i => (-m i).toNat) Finset.univ
  have e : restrictConjCharacter x.W 1 (ch ρ) + ∑ i, (-m i).toNat • induceCharacter x.W (y i).W (θ i) =
      ∑ i, (m i).toNat • induceCharacter x.W (y i).W (θ i) := by
    rw [k2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
    congr 1
    exact_mod_cast (show m i + (-m i).toNat = (m i).toNat by omega)
  rw [← e] at hP
  have := dim_eq hP.1 (isCharacter_add₃ hτ hQ.1)
  rw [this] at hP
  exact HasIntegralConductorExponent.cancel hE hτ hQ hP
theorem hasIntegralConductorExponent_sum (hE : EpsilonExponentProperties) (hA : ArtinConductorInduction₂) (hC : Chr) (x : Pt) (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ)) :
    ∃ n, HasIntegralConductorExponent x (M.map fun a => a.1.1 * nrm x.k x.P a.2).sum n := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simpa using hasIntegralConductorExponent_zero hE⟩
  | cons a M ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨n, ρ, N, t, f, h, e⟩ := LocalCoefficients.Loc.WeilGroupRankOne.dec.art x a.1
    refine ⟨n + k, ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, e]
    exact (((hasIntegralConductorExponent_rep hE hA hC x ρ f h).tw hE _).tw hE _).add hE hk
theorem artEps_main (hE : EpsilonExponentProperties) (hQ : TotallyRealModularity.EllipticConductor.Quot) (hA : ArtinConductorInduction₂) (hC : Chr) : EpsilonExponentArtinConductor := by
  intro x N n θ hL hθ hF
  obtain ⟨k, hk⟩ := hasIntegralConductorExponent_sum hE hA hC x (dec x.k x.P θ)
  rw [LocalCoefficients.Loc.WeilGroupRankOne.dec.ex x n θ hθ] at hk
  obtain ⟨h1, a, ⟨N₀, f0, ha⟩, ea⟩ := hk
  obtain rfl := dim_eq hθ h1
  have := hL.1
  obtain ⟨M, fM, hn, l1, l2⟩ := WeilDeligneTheory.exists_normal_gal_le_gal (inferInstance : FiniteDimensional ℚ ↥(N₀ ⊔ N)) x.fd
  have l3 : N₀ ⊔ N ≤ M := le_of_gal l1
  have lM : Lev x M := ⟨fM, le_of_gal l2, fun g _ t ht => hn.conj_mem t ht g⟩
  exact ⟨a, (hQ x N M θ hL lM (le_sup_right.trans l3) hF).symm.trans (ha M lM (le_sup_left.trans l3)), ea⟩
end TotallyRealModularity.EllipticConductor.ArtinExponentAdditivity
end
end
section
namespace TotallyRealModularity.EllipticConductor
theorem artEpsOf : ArtinEpsilonExponentImplication := ArtinExponentAdditivity.artEps_main
end TotallyRealModularity.EllipticConductor
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace TotallyRealModularity.EllipticConductor.InertiaQuotientCharacters.ArtinConductorCharacter

theorem finite_inertiaQuotientGroup_of_lev {x : Pt} {N : Fld} (h : TotallyRealModularity.EllipticConductor.Lev x N) : Finite (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N) := by
  have hi : (Gal N).index ≠ 0 := (gal_fi h.1).1
  have h2 : ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)).index ≠ 0 := fun e =>
    hi (Subgroup.index_eq_zero_of_relIndex_eq_zero e)
  have : ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)).FiniteIndex := ⟨h2⟩
  exact Subgroup.finite_quotient_of_finiteIndex

theorem chQ_apply_of_mem (x : Pt) (χ : x.Kˣ →* ℂˣ) {g : G} (h : g ∈ x.W) : chQ x χ g = χ (weilReciprocityMap x ⟨g, h⟩) :=
  subgroupExtendByZero_of_mem₂ _ h

theorem chQ_mul_of_mem_weil (x : Pt) (χ : x.Kˣ →* ℂˣ) {a b : G} (ha : a ∈ x.W) (hb : b ∈ x.W) :
    chQ x χ (a * b) = chQ x χ a * chQ x χ b := by
  rw [chQ_apply_of_mem x χ (x.W.mul_mem ha hb), chQ_apply_of_mem x χ ha, chQ_apply_of_mem x χ hb]
  have : (⟨a * b, x.W.mul_mem ha hb⟩ : x.W) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [this, map_mul, map_mul, Units.val_mul]

theorem chQ_one (x : Pt) (χ : x.Kˣ →* ℂˣ) : chQ x χ 1 = 1 := by
  rw [chQ_apply_of_mem x χ x.W.one_mem]
  have : (⟨1, x.W.one_mem⟩ : x.W) = 1 := rfl
  rw [this, map_one, map_one, Units.val_one]

theorem fac_iff {x : Pt} {N : Fld} {χ : x.Kˣ →* ℂˣ} :
    TotallyRealModularity.EllipticConductor.Fac x N (chQ x χ) ↔ ∀ h ∈ LocalInertiaGroup x.k x.P ⊓ Gal N, chQ x χ h = 1 := by
  constructor
  · intro H h hh
    have := H 1 (LocalInertiaGroup x.k x.P).one_mem h hh
    rwa [one_mul, chQ_one] at this
  · intro H g hg h hh
    have W := LocalCoefficients.wlf.weil
    rw [chQ_mul_of_mem_weil x χ ((W.le x).1 hg) ((W.le x).1 hh.1), H h hh, mul_one]

theorem unit_rec {x : Pt} {u : x.Kˣ} (hu : Valued.v (u : x.K) = 1) :
    ∃ w : x.W, weilReciprocityMap x w = u ∧ (w : G) ∈ LocalInertiaGroup x.k x.P := by
  obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj x u
  refine ⟨w, rfl, ?_⟩
  rw [LocalCoefficients.wlf.rc.val, WithZero.exp_eq_one] at hu
  exact ((LocalCoefficients.wlf.weil.ker x w w.2).1).1 hu

theorem rec_unit {x : Pt} (w : x.W) (hw : (w : G) ∈ LocalInertiaGroup x.k x.P) : Valued.v (weilReciprocityMap x w : x.K) = 1 := by
  rw [LocalCoefficients.wlf.rc.val, ((LocalCoefficients.wlf.weil.ker x w w.2).1).2 hw, WithZero.exp_zero]

theorem chQ_eq_one_iff_of_mem_inertia {x : Pt} {χ χ' : x.Kˣ →* ℂˣ}
    (h : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → (χ u = 1 ↔ χ' u = 1)) :
    ∀ g ∈ LocalInertiaGroup x.k x.P, (chQ x χ g = 1 ↔ chQ x χ' g = 1) := fun g hg => by
  have gW := (LocalCoefficients.wlf.weil.le x).1 hg
  rw [chQ_apply_of_mem x χ gW, chQ_apply_of_mem x χ' gW, ← Units.val_one, Units.val_inj, Units.val_inj]
  exact h _ (rec_unit ⟨g, gW⟩ hg)

theorem cond_congr {x : Pt} {χ χ' : x.Kˣ →* ℂˣ}
    (h : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → (χ u = 1 ↔ χ' u = 1)) : WeilDeligneTheory.cond x χ = WeilDeligneTheory.cond x χ' := by
  unfold WeilDeligneTheory.cond
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun u => imp_congr_right fun hu => imp_congr_right fun _ => h u hu

theorem artin_sum {x : Pt} {N : Fld} (h : TotallyRealModularity.EllipticConductor.Lev x N) (s : Finset ℕ) (θ : ℕ → G → ℂ) :
    TotallyRealModularity.EllipticConductor.artin x N (∑ j ∈ s, θ j) = ∑ j ∈ s, TotallyRealModularity.EllipticConductor.artin x N (θ j) := by
  have := finite_inertiaQuotientGroup_of_lev h
  have := Fintype.ofFinite (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N)
  simp only [TotallyRealModularity.EllipticConductor.artin, finsum_eq_sum_of_fintype, Finset.sum_apply, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

theorem artin_triv {x : Pt} {N : Fld} {θ : G → ℂ} (h : ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = θ 1) :
    TotallyRealModularity.EllipticConductor.artin x N θ = 0 := by
  have e : ∀ g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N, (TotallyRealModularity.EllipticConductor.iOf N x.P g.out : ℂ) * (θ 1 - θ g.out) = 0 := fun g => by
    rw [h _ g.out.2, sub_self, mul_zero]
  simp only [TotallyRealModularity.EllipticConductor.artin, e, finsum_zero, zero_div]

theorem finsum_chQ_sub_eq_zero_of_trivial {x : Pt} {N : Fld} {χ : x.Kˣ →* ℂˣ} {H : Subgroup G} (hc : ∀ h ∈ H ⊓ LocalInertiaGroup x.k x.P, chQ x χ h = 1) :
    ∑ᶠ g ∈ {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N | (g.out : G) ∈ H}, (chQ x χ 1 - chQ x χ g.out) = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun g hg => ?_
  rw [hc _ ⟨hg, g.out.2⟩, chQ_one, sub_self]

theorem finsum_chQ_sub_eq_card {x : Pt} {N : Fld} {χ : x.Kˣ →* ℂˣ} (hL : TotallyRealModularity.EllipticConductor.Lev x N) (hF : TotallyRealModularity.EllipticConductor.Fac x N (chQ x χ))
    {H : Subgroup G} (hH : LocalInertiaGroup x.k x.P ⊓ Gal N ≤ H) (hc : ¬ ∀ h ∈ H ⊓ LocalInertiaGroup x.k x.P, chQ x χ h = 1) :
    ∑ᶠ g ∈ {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N | (g.out : G) ∈ H}, (chQ x χ 1 - chQ x χ g.out) =
      Nat.card {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N | (g.out : G) ∈ H} := by
  have := finite_inertiaQuotientGroup_of_lev hL
  have := Fintype.ofFinite (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N)
  simp only [not_forall] at hc
  obtain ⟨h0, ⟨h0H, h0I⟩, h0c⟩ := hc
  have W := LocalCoefficients.wlf.weil
  let F : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N → ℂ := fun g => if (g.out : G) ∈ H then chQ x χ g.out else 0
  let a : LocalInertiaGroup x.k x.P := ⟨h0, h0I⟩
  have key : ∀ g, F (a • g) = chQ x χ h0 * F g := fun g => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)) (a * g.out)
    have e : a • g = ((a * g.out : LocalInertiaGroup x.k x.P) : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N) := by
      conv_lhs => rw [← QuotientGroup.out_eq' g]
      rfl
    have kI : ((k : LocalInertiaGroup x.k x.P) : G) ∈ LocalInertiaGroup x.k x.P ⊓ Gal N := ⟨(k : LocalInertiaGroup x.k x.P).2, k.2⟩
    have e2 : ((a • g).out : G) = h0 * g.out * ((k : LocalInertiaGroup x.k x.P) : G) := by
      rw [e, hk]; rfl
    have m1 : ((a • g).out : G) ∈ H ↔ (g.out : G) ∈ H := by
      rw [e2, H.mul_mem_cancel_right (hH kI), H.mul_mem_cancel_left h0H]
    simp only [F, m1]
    split_ifs
    · rw [e2, hF _ ((LocalInertiaGroup x.k x.P).mul_mem h0I g.out.2) _ kI,
        chQ_mul_of_mem_weil x χ ((W.le x).1 h0I) ((W.le x).1 g.out.2)]
    · rw [mul_zero]
  have hT : ∑ g, F g = 0 := by
    have e := Equiv.sum_comp (MulAction.toPerm a : Equiv.Perm (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N)) F
    simp only [MulAction.toPerm_apply, key, ← Finset.mul_sum] at e
    have : (chQ x χ h0 - 1) * ∑ g, F g = 0 := by rw [sub_mul, e, one_mul, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h0c)
  rw [finsum_mem_eq_toFinset_sum]
  have e3 : ∀ g ∈ {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N | (g.out : G) ∈ H}.toFinset, chQ x χ 1 - chQ x χ g.out = 1 - F g := fun g hg => by
    rw [Set.mem_toFinset] at hg
    simp only [F, if_pos (show (g.out : G) ∈ H from hg), chQ_one]
  rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib]
  have e4 : ∑ g ∈ {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N | (g.out : G) ∈ H}.toFinset, F g = ∑ g, F g := by
    refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
    rw [Set.mem_toFinset] at hg
    simp only [F, if_neg (show ¬ (g.out : G) ∈ H from hg)]
  rw [e4, hT, sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Set.toFinset_card,
    Nat.card_eq_fintype_card]

theorem artin_congr (hR : TotallyRealModularity.EllipticConductor.RamificationGroupProperties) {x : Pt} {N : Fld} (hL : TotallyRealModularity.EllipticConductor.Lev x N) {χ χ' : x.Kˣ →* ℂˣ}
    (hF : TotallyRealModularity.EllipticConductor.Fac x N (chQ x χ)) (hF' : TotallyRealModularity.EllipticConductor.Fac x N (chQ x χ'))
    (hk : ∀ g ∈ LocalInertiaGroup x.k x.P, (chQ x χ g = 1 ↔ chQ x χ' g = 1)) :
    TotallyRealModularity.EllipticConductor.artin x N (chQ x χ) = TotallyRealModularity.EllipticConductor.artin x N (chQ x χ') := by
  rw [hR.sum x N _ hL hF, hR.sum x N _ hL hF']
  refine finsum_congr fun i => ?_
  obtain ⟨H, h1, h2, -⟩ := hR.grp x N i hL
  have e : {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N | TotallyRealModularity.EllipticConductor.InRam N x.P i g.out} = {g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup x N | (g.out : G) ∈ H} := by
    ext g
    simp only [Set.mem_ofPred_eq, h1, g.out.2, true_and]
  rw [e]
  by_cases c : ∀ h ∈ H ⊓ LocalInertiaGroup x.k x.P, chQ x χ h = 1
  · have c' : ∀ h ∈ H ⊓ LocalInertiaGroup x.k x.P, chQ x χ' h = 1 := fun h hh => (hk h hh.2).1 (c h hh)
    rw [finsum_chQ_sub_eq_zero_of_trivial c, finsum_chQ_sub_eq_zero_of_trivial c']
  · have c' : ¬ ∀ h ∈ H ⊓ LocalInertiaGroup x.k x.P, chQ x χ' h = 1 := fun c' => c fun h hh => (hk h hh.2).2 (c' h hh)
    rw [finsum_chQ_sub_eq_card hL hF h2 c, finsum_chQ_sub_eq_card hL hF' h2 c']

theorem epsilonExponent_zero (hE : TotallyRealModularity.EllipticConductor.EpsilonExponentProperties) (x : Pt) : TotallyRealModularity.EllipticConductor.HasEpsilonExponent₄ x 0 0 := by
  have h0 : IsCh x.k x.P 0 0 := (IsSmoothCharacterBounded.zero (b := False)).isWeilCharacter₂
  obtain ⟨m, hm⟩ := hE.exi x 0 0 h0
  have h2 := hE.add x 0 0 0 0 m m h0 h0 hm hm
  rw [add_zero] at h2
  have := hE.uniq x 0 m (m + m) hm h2
  have e : m = 0 := by linarith
  rwa [e] at hm

theorem isCh_and_epsilonExponent_sum (hE : TotallyRealModularity.EllipticConductor.EpsilonExponentProperties) (x : Pt) (θ : ℕ → G → ℂ) (e : ℕ → ℝ)
    (h : ∀ j, IsCh x.k x.P 1 (θ j) ∧ TotallyRealModularity.EllipticConductor.HasEpsilonExponent₄ x (θ j) (e j)) (m : ℕ) :
    IsCh x.k x.P m (∑ j ∈ Finset.range m, θ j) ∧
      TotallyRealModularity.EllipticConductor.HasEpsilonExponent₄ x (∑ j ∈ Finset.range m, θ j) (∑ j ∈ Finset.range m, e j) := by
  induction m with
  | zero => exact ⟨by simpa using (IsSmoothCharacterBounded.zero (b := False)).isWeilCharacter₂, by simpa using epsilonExponent_zero hE x⟩
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ⟨((isWeilCharacter_iff.1 ih.1).add (isWeilCharacter_iff.1 (h m).1)).isWeilCharacter₂,
      hE.add x m 1 _ _ _ _ ih.1 (h m).1 ih.2 (h m).2⟩

theorem exists_le_decomposition_eq_and_field_le (x : Pt) {N : Fld} (hN : FiniteDimensional ℚ N) (hn : (Gal N).Normal) (hk : Gal N ≤ Gal x.k)
    (H : Subgroup G) (h1 : H ≤ x.D) (h2 : x.D ⊓ Gal N ≤ H) : ∃ y : Pt, x.IsLocalExtension y ∧ y.D = H ∧ y.k ≤ N := by
  have ho : IsOpen ((H ⊔ Gal N : Subgroup G) : Set G) := Subgroup.isOpen_mono le_sup_right (isOpen_Gal N)
  let k' : Fld := IntermediateField.fixedField (H ⊔ Gal N)
  have e : Gal k' = H ⊔ Gal N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H ⊔ Gal N, Subgroup.isClosed_of_isOpen _ ho⟩
  have l1 : k' ≤ N := fun z hz => mem_of_fixed fun g hg => mem_Gal.1 (e.ge (Subgroup.mem_sup_right hg)) z hz
  have fd : FiniteDimensional ℚ k' := FiniteDimensional.of_injective (IntermediateField.inclusion l1).toLinearMap
    (IntermediateField.inclusion_injective l1)
  refine ⟨ptP k' fd x.P x.max, ⟨fun z hz => mem_of_fixed fun g hg => ?_, rfl⟩, le_antisymm ?_ ?_, l1⟩
  · exact mem_Gal.1 ((sup_le (h1.trans inf_le_right) hk) (e.le hg)) z hz
  · rintro g ⟨a, b⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le b)
    exact H.mul_mem hu (h2 ⟨⟨(Subgroup.mul_mem_cancel_left _ (h1 hu).1).1 a, hk hv⟩, hv⟩)
  · exact fun g hg => ⟨(h1 hg).1, e.ge (Subgroup.mem_sup_left hg)⟩

end TotallyRealModularity.EllipticConductor.InertiaQuotientCharacters.ArtinConductorCharacter
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory TotallyRealModularity.EllipticConductor.InertiaQuotientCharacters.ArtinConductorCharacter
noncomputable section
namespace TotallyRealModularity.EllipticConductor.InertiaQuotientCharacters.CharacterConductorExponent

def PowTrivialOnUnits (x : Pt) (χ : x.Kˣ →* ℂˣ) (M : ℕ) : Prop := ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → χ u ^ M = 1

theorem chQ_coe (x : Pt) (χ : x.Kˣ →* ℂˣ) (w : x.W) : chQ x χ (w : G) = χ (weilReciprocityMap x w) := subgroupExtendByZero_coe _ w

theorem conj_comm (a b : ℂˣ) : a⁻¹ * b * a = b := by rw [mul_comm, mul_inv_cancel_left]

theorem twist (x : Pt) (χ : x.Kˣ →* ℂˣ) (hc : Continuous χ) : ∃ (N₁ : Fld) (χ₀ : x.Kˣ →* ℂˣ),
    FiniteDimensional ℚ N₁ ∧ Continuous χ₀ ∧ (∀ g : x.W, (g : G) ∈ Gal N₁ → χ₀ (weilReciprocityMap x g) = 1) ∧
    ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → χ₀ u = χ u := by
  have W := LocalCoefficients.wlf.weil
  have R := LocalCoefficients.wlf.rc
  obtain ⟨ρ, hs, hρ⟩ := (R.ch1 x (chQ x χ)).2 ⟨χ, hc, rfl⟩
  have hirr : Irred ρ := ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩
  obtain ⟨N₁, f₁, z, hz⟩ := struct W hs hirr
  obtain ⟨χ₀, hc0, e0⟩ := (R.ch1 x _).1 ⟨twR (weilNormHom W x (-z)) ρ, hs.tw W (-z), rfl⟩
  have e1 : chQ x χ₀ = chQ x χ * nrm x.k x.P (-z) := by rw [← e0, character_twist_weilNormHom, ← hρ]
  refine ⟨N₁, χ₀, f₁, hc0, fun g hg => ?_, fun u hu => ?_⟩
  · have h2 : ch (twR (weilNormHom W x (-z)) ρ) g = 1 := by
      rw [ch, subgroupExtendByZero_coe, hz g hg]; simp
    rw [e0, chQ_coe] at h2
    exact Units.ext h2
  · obtain ⟨w, rfl, hw⟩ := unit_rec hu
    have := congrFun e1 w
    rw [Pi.mul_apply, nrm_I W x _ hw, mul_one, chQ_coe, chQ_coe] at this
    exact Units.ext this

theorem exists_y (x : Pt) {N₂ : Fld} (f₂ : FiniteDimensional ℚ N₂) (n₂ : (Gal N₂).Normal) (k₂ : x.k ≤ N₂)
    (χ₀ : x.Kˣ →* ℂˣ) (t₀ : ∀ g : x.W, (g : G) ∈ Gal N₂ → χ₀ (weilReciprocityMap x g) = 1) :
    ∃ y : Pt, x.IsLocalExtension y ∧ y.k ≤ N₂ ∧ ∀ g : x.W, ((g : G) ∈ y.W ↔ χ₀ (weilReciprocityMap x g) = 1) := by
  have W := LocalCoefficients.wlf.weil
  let H : Subgroup G :=
    { carrier := {d | d ∈ x.D ∧ ∃ w : x.W, (w : G)⁻¹ * d ∈ Gal N₂ ∧ χ₀ (weilReciprocityMap x w) = 1}
      one_mem' := ⟨x.D.one_mem, 1, by simp, by simp⟩
      mul_mem' := by
        rintro a b ⟨ha, wa, ha', ea⟩ ⟨hb, wb, hb', eb⟩
        refine ⟨x.D.mul_mem ha hb, wa * wb, ?_, by rw [map_mul, map_mul, ea, eb, one_mul]⟩
        have e : ((wa * wb : x.W) : G)⁻¹ * (a * b) =
            (wb : G)⁻¹ * ((wa : G)⁻¹ * a) * (wb : G)⁻¹⁻¹ * ((wb : G)⁻¹ * b) := by
          simp only [Subgroup.coe_mul]; group
        rw [e]
        exact (Gal N₂).mul_mem (n₂.conj_mem _ ha' _) hb'
      inv_mem' := by
        rintro a ⟨ha, w, hw, ew⟩
        refine ⟨x.D.inv_mem ha, w⁻¹, ?_, by rw [map_inv, map_inv, ew, inv_one]⟩
        have e : ((w⁻¹ : x.W) : G)⁻¹ * a⁻¹ = (w : G) * ((w : G)⁻¹ * a)⁻¹ * (w : G)⁻¹ := by
          simp only [Subgroup.coe_inv]; group
        rw [e]
        exact n₂.conj_mem _ ((Gal N₂).inv_mem hw) _ }
  obtain ⟨y, hxy, hyD, hyk⟩ := exists_le_decomposition_eq_and_field_le x f₂ n₂ (Gal_anti k₂) H (fun d hd => hd.1)
    (fun d hd => ⟨hd.1, 1, by simpa using hd.2, by simp⟩)
  refine ⟨y, hxy, hyk, fun g => ?_⟩
  rw [WeilDeligneTheory.E.memW hxy, hyD]
  constructor
  · rintro ⟨-, -, w, hw, ew⟩
    have hm : (w : G)⁻¹ * g ∈ x.W := x.W.mul_mem (x.W.inv_mem w.2) g.2
    have := t₀ ⟨_, hm⟩ hw
    have e : (⟨(w : G)⁻¹ * g, hm⟩ : x.W) = w⁻¹ * g := rfl
    rw [e, map_mul, map_mul, map_inv, map_inv, ew, inv_one, one_mul] at this
    exact this
  · intro h
    exact ⟨g.2, (W.le x).2 g.2, g, by simp, h⟩

theorem exists_ord {x : Pt} {N : Fld} {χ : x.Kˣ →* ℂˣ} (hL : TotallyRealModularity.EllipticConductor.Lev x N) (hF : TotallyRealModularity.EllipticConductor.Fac x N (chQ x χ)) :
    ∃ M, 0 < M ∧ PowTrivialOnUnits x χ M := by
  obtain ⟨N', f', n', g', -⟩ := exists_normal_gal_le_gal hL.1 hL.1
  have hi : (Gal N').index ≠ 0 := (gal_fi f').1
  have h2 : ((Gal N').subgroupOf (LocalInertiaGroup x.k x.P)).index ≠ 0 := fun e =>
    hi (Subgroup.index_eq_zero_of_relIndex_eq_zero e)
  refine ⟨((Gal N').subgroupOf (LocalInertiaGroup x.k x.P)).index, Nat.pos_of_ne_zero h2, fun u hu => ?_⟩
  obtain ⟨w, rfl, hw⟩ := unit_rec hu
  have hq : (((⟨w, hw⟩ : LocalInertiaGroup x.k x.P) : LocalInertiaGroup x.k x.P ⧸ (Gal N').subgroupOf (LocalInertiaGroup x.k x.P))) ^
      ((Gal N').subgroupOf (LocalInertiaGroup x.k x.P)).index = 1 := pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hq
  have e := fac_iff.1 hF ((w : G) ^ ((Gal N').subgroupOf (LocalInertiaGroup x.k x.P)).index)
    ⟨(LocalInertiaGroup x.k x.P).pow_mem hw _, g' (by simpa using hq)⟩
  rw [← Subgroup.coe_pow, chQ_coe] at e
  rw [← map_pow, ← map_pow]
  exact Units.val_eq_one.1 e

theorem artin_chQ_eq_cond_step (hE : TotallyRealModularity.EllipticConductor.EpsilonExponentProperties) (hR : TotallyRealModularity.EllipticConductor.RamificationGroupProperties) (hQ : TotallyRealModularity.EllipticConductor.Quot) (hA : TotallyRealModularity.EllipticConductor.ArtinConductorInduction₂) (M : ℕ) (hM : 0 < M)
    (ih : ∀ M' < M, 0 < M' → ∀ (x : Pt) (N : Fld) (χ : x.Kˣ →* ℂˣ), TotallyRealModularity.EllipticConductor.Lev x N → Continuous χ →
      TotallyRealModularity.EllipticConductor.Fac x N (chQ x χ) → PowTrivialOnUnits x χ M' → TotallyRealModularity.EllipticConductor.artin x N (chQ x χ) = WeilDeligneTheory.cond x χ)
    (x : Pt) (N : Fld) (χ : x.Kˣ →* ℂˣ) (hL : TotallyRealModularity.EllipticConductor.Lev x N) (hc : Continuous χ)
    (hF : TotallyRealModularity.EllipticConductor.Fac x N (chQ x χ)) (ho : PowTrivialOnUnits x χ M) : TotallyRealModularity.EllipticConductor.artin x N (chQ x χ) = WeilDeligneTheory.cond x χ := by
  have W := LocalCoefficients.wlf.weil
  have R := LocalCoefficients.wlf.rc
  obtain ⟨N₁, χ₀, f₁, hc0, t₁, a₀⟩ := twist x χ hc
  obtain ⟨N₂, f₂, n₂, g₂, g₂₁⟩ := exists_normal_gal_le_gal hL.1 f₁
  have lN : N ≤ N₂ := fun z hz => mem_of_fixed fun g hg => mem_Gal.1 (g₂ hg) z hz
  have k₂ : x.k ≤ N₂ := hL.2.1.trans lN
  have hL₂ : TotallyRealModularity.EllipticConductor.Lev x N₂ := ⟨f₂, k₂, fun g _ h hh => n₂.conj_mem h hh g⟩
  have hF₂ : TotallyRealModularity.EllipticConductor.Fac x N₂ (chQ x χ) := fac_iff.2 fun h hh => fac_iff.1 hF h ⟨hh.1, g₂ hh.2⟩
  rw [← hQ x N N₂ _ hL hL₂ lN hF]
  obtain ⟨y, hxy, hyk, memY⟩ := exists_y x f₂ n₂ k₂ χ₀ fun g hg => t₁ g (g₂₁ hg)
  obtain ⟨-, f, -, hq, -, hfi, -⟩ := W.sub x y hxy
  set m := y.W.relIndex x.W with hm
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → x.Kˣ →* ℂˣ, ψ = fun j => χ * χ₀ ^ j := ⟨_, rfl⟩
  have ψapp : ∀ j u, ψ j u = χ u * χ₀ u ^ j := fun j u => by
    rw [hψ]; simp only [MonoidHom.mul_apply, MonoidHom.pow_apply]
  have hψu : ∀ j (u : x.Kˣ), Valued.v (u : x.K) = 1 → ψ j u = χ u ^ (1 + j) := fun j u hu => by
    rw [ψapp, a₀ u hu, add_comm, pow_succ']
  have cψ : ∀ j, Continuous (ψ j) := fun j => by
    have : ⇑(ψ j) = fun u => χ u * χ₀ u ^ j := funext (ψapp j)
    rw [this]; exact hc.mul (hc0.pow j)
  have fψ : ∀ j, TotallyRealModularity.EllipticConductor.Fac x N₂ (chQ x (ψ j)) := fun j => fac_iff.2 fun h hh => by
    have hW' := (W.le x).1 hh.1
    have e := fac_iff.1 hF₂ h hh
    rw [chQ_apply_of_mem x χ hW'] at e
    rw [chQ_apply_of_mem x _ hW', hψu j _ (rec_unit ⟨h, hW'⟩ hh.1), Units.val_eq_one.1 e, one_pow, Units.val_one]
  have ov : Ov x y 1 := ⟨hxy.1, one_mem _, by simp [hxy.2]⟩
  have c0 : IsCh x.k x.P 1 (chQ x χ) := (R.ch1 x _).2 ⟨χ, hc, rfl⟩
  have cy : IsCh y.k y.P 1 (restrictConjCharacter y.W 1 (chQ x χ)) := (ov.res W (isWeilCharacter_iff.1 c0)).isWeilCharacter₂
  have ty : ∀ g ∈ LocalInertiaGroup y.k y.P, restrictConjCharacter y.W 1 (chQ x χ) g = 1 := fun g hg => by
    have gy : g ∈ y.W := (W.le y).1 hg
    have gx : g ∈ x.W := ((WeilDeligneTheory.E.memW hxy).1 gy).1
    have gI : g ∈ LocalInertiaGroup x.k x.P := ⟨hxy.2 ▸ hg.1, Gal_anti hxy.1 hg.2⟩
    rw [restrictConjCharacter_of_mem gy, inv_one, one_mul, mul_one, chQ_apply_of_mem x χ gx, ← a₀ _ (rec_unit ⟨g, gx⟩ gI),
      (memY ⟨g, gx⟩).1 gy, Units.val_one]
  obtain ⟨χy, hcy, ey⟩ := (R.ch1 y _).1 cy
  have cdy : WeilDeligneTheory.cond y χy = 0 := Nat.sInf_eq_zero.2 (Or.inl fun u hu _ => by
    obtain ⟨w, rfl, hw⟩ := unit_rec hu
    have := congrFun ey w
    rw [ty w hw, chQ_coe] at this
    exact Units.ext this.symm)
  have ex_y : TotallyRealModularity.EllipticConductor.HasEpsilonExponent₄ y (restrictConjCharacter y.W 1 (chQ x χ)) (((0 : ℕ) : ℝ) + (nPsi y (psi y) : ℝ)) := by
    have := hE.one y χy hcy
    rwa [cdy, ← ey] at this
  have ex_ind := hE.ind x y 1 _ _ f hxy hq cy ex_y
  have hfin : Finite (x.W ⧸ y.W.subgroupOf x.W) := Subgroup.finite_quotient_of_finiteIndex
  have pm : ∀ g : x.W, χ₀ (weilReciprocityMap x g) ^ m = 1 := fun g => by
    let φ : x.W →* ℂˣ := χ₀.comp (weilReciprocityMap x)
    have hk : y.W.subgroupOf x.W = φ.ker := by
      ext g; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, memY]; rfl
    have em : m = Nat.card (x.W ⧸ φ.ker) := by rw [hm, ← hk]; rfl
    have h1 : ((g : x.W ⧸ φ.ker)) ^ Nat.card (x.W ⧸ φ.ker) = 1 := pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow] at h1
    rw [em]; exact h1
  have hind : induceCharacter x.W y.W (restrictConjCharacter y.W 1 (chQ x χ)) = ∑ j ∈ Finset.range m, chQ x (ψ j) := by
    funext g
    rw [Finset.sum_apply]
    by_cases hg : g ∈ x.W
    · set r := weilReciprocityMap x ⟨g, hg⟩
      have e1 : ∀ j ∈ Finset.range m, chQ x (ψ j) g = (χ r : ℂ) * (χ₀ r : ℂ) ^ j := fun j _ => by
        rw [chQ_apply_of_mem x _ hg, ψapp, Units.val_mul, Units.val_pow_eq_pow_val]
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, induceCharacter, subgroupExtendByZero_of_mem₂ _ hg]
      have e2 : ∀ c : x.W ⧸ y.W.subgroupOf x.W,
          restrictConjCharacter y.W 1 (chQ x χ) ((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W) : G) =
            if χ₀ r = 1 then (χ r : ℂ) else 0 := fun c => by
        have hc' : χ₀ (weilReciprocityMap x (c.out⁻¹ * ⟨g, hg⟩ * c.out)) = χ₀ r := by
          simp only [map_mul, map_inv, conj_comm, r]
        have hχ : χ (weilReciprocityMap x (c.out⁻¹ * ⟨g, hg⟩ * c.out)) = χ r := by
          simp only [map_mul, map_inv, conj_comm, r]
        by_cases h0 : χ₀ r = 1
        · have hy : ((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W) : G) ∈ y.W := (memY _).2 (hc'.trans h0)
          rw [if_pos h0, restrictConjCharacter_of_mem hy, inv_one, one_mul, mul_one, chQ_coe, hχ]
        · have hy : ((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W) : G) ∉ y.W := fun h => h0 (hc'.symm.trans ((memY _).1 h))
          rw [if_neg h0, restrictConjCharacter_of_not_mem hy]
      have := Fintype.ofFinite (x.W ⧸ y.W.subgroupOf x.W)
      rw [finsum_congr e2, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      change (m : ℂ) * _ = _
      by_cases h0 : χ₀ r = 1
      · rw [if_pos h0, h0, Units.val_one, Finset.sum_congr rfl fun j _ => one_pow j, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one, mul_comm]
      · have hne : (χ₀ r : ℂ) ≠ 1 := fun h => h0 (Units.val_eq_one.1 h)
        have hp : (χ₀ r : ℂ) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, pm, Units.val_one]
        rw [if_neg h0, mul_zero, geom_sum_eq hne, hp, sub_self, zero_div, mul_zero]
    · rw [induceCharacter, subgroupExtendByZero_of_not_mem _ hg]
      exact (Finset.sum_eq_zero fun j _ => subgroupExtendByZero_of_not_mem _ hg).symm
  rw [hind] at ex_ind
  have ex_sum := (isCh_and_epsilonExponent_sum hE x (fun j => chQ x (ψ j))
    (fun j => ((WeilDeligneTheory.cond x (ψ j) : ℕ) : ℝ) + ((nPsi x (psi x) : ℤ) : ℝ))
    (fun j => ⟨(R.ch1 x _).2 ⟨ψ j, cψ j, rfl⟩, hE.one x (ψ j) (cψ j)⟩) m).2
  have eqR := hE.uniq x _ _ _ ex_ind ex_sum
  have eqZ : (f : ℤ) * nPsi y (psi y) = ∑ j ∈ Finset.range m, ((WeilDeligneTheory.cond x (ψ j) : ℤ) + nPsi x (psi x)) := by
    have : ((f : ℤ) * nPsi y (psi y) : ℝ) = ((∑ j ∈ Finset.range m, ((WeilDeligneTheory.cond x (ψ j) : ℤ) + nPsi x (psi x)) : ℤ) : ℝ) := by
      push_cast; rw [← eqR]; push_cast; ring
    exact_mod_cast this
  have fy : TotallyRealModularity.EllipticConductor.Fac y N₂ (restrictConjCharacter y.W 1 (chQ x χ)) := fun g hg h hh => by
    rw [ty g hg, ty (g * h) ((LocalInertiaGroup y.k y.P).mul_mem hg hh.1)]
  obtain ⟨-, hAi⟩ := hA x y N₂ 1 _ f hxy hyk hL₂ hq cy fy
  have art0 : TotallyRealModularity.EllipticConductor.artin y N₂ (restrictConjCharacter y.W 1 (chQ x χ)) = 0 :=
    artin_triv fun g hg => by rw [ty g hg, ty 1 (LocalInertiaGroup y.k y.P).one_mem]
  rw [art0, hind, artin_sum hL₂] at hAi
  have eqC : ∑ j ∈ Finset.range m, TotallyRealModularity.EllipticConductor.artin x N₂ (chQ x (ψ j)) =
      ∑ j ∈ Finset.range m, ((WeilDeligneTheory.cond x (ψ j) : ℕ) : ℂ) := by
    have h1 := congrArg (fun t : ℤ => (t : ℂ)) eqZ
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_add] at h1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    push_cast at hAi
    linear_combination hAi + h1
  have hterm : ∀ j ∈ Finset.range m, TotallyRealModularity.EllipticConductor.artin x N₂ (chQ x (ψ j)) - ((WeilDeligneTheory.cond x (ψ j) : ℕ) : ℂ) =
      if Nat.Coprime (1 + j) M then TotallyRealModularity.EllipticConductor.artin x N₂ (chQ x χ) - ((WeilDeligneTheory.cond x χ : ℕ) : ℂ) else 0 := fun j _ => by
    split_ifs with hcop
    · have hk : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → (χ u = 1 ↔ ψ j u = 1) := fun u hu => by
        rw [hψu j u hu]
        constructor
        · intro h; rw [h, one_pow]
        · intro h
          have := pow_gcd_eq_one.2 ⟨h, ho u hu⟩
          rwa [Nat.Coprime.gcd_eq_one hcop, pow_one] at this
      rw [artin_congr hR hL₂ hF₂ (fψ j) (chQ_eq_one_iff_of_mem_inertia hk), cond_congr hk]
    · have dpos : 0 < Nat.gcd (1 + j) M := Nat.gcd_pos_of_pos_right _ hM
      have d1 : Nat.gcd (1 + j) M ≠ 1 := hcop
      obtain ⟨a, ha⟩ := Nat.gcd_dvd_left (1 + j) M
      obtain ⟨b, hb⟩ := Nat.gcd_dvd_right (1 + j) M
      have bpos : 0 < b := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hb; omega
      have blt : b < M := by
        have : 2 ≤ Nat.gcd (1 + j) M := by omega
        nlinarith
      have ord' : PowTrivialOnUnits x (ψ j) b := fun u hu => by
        rw [hψu j u hu, ← pow_mul, ha, show Nat.gcd (1 + j) M * a * b = Nat.gcd (1 + j) M * b * a by ring,
          ← hb, pow_mul, ho u hu, one_pow]
      rw [ih b blt bpos x N₂ (ψ j) hL₂ (cψ j) (fψ j) ord', sub_self]
  have hsum : ∑ j ∈ Finset.range m,
      (if Nat.Coprime (1 + j) M then TotallyRealModularity.EllipticConductor.artin x N₂ (chQ x χ) - ((WeilDeligneTheory.cond x χ : ℕ) : ℂ) else 0) = 0 := by
    rw [← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, eqC, sub_self]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
  have m0 : 0 < m := Nat.pos_of_ne_zero hfi.1
  have hpos : ((Finset.range m).filter fun j => Nat.Coprime (1 + j) M).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 m0, by simp⟩⟩
  rcases mul_eq_zero.1 hsum with h | h
  · exact absurd (by exact_mod_cast h) hpos
  · exact sub_eq_zero.1 h

theorem artin_chQ_eq_cond (hE : TotallyRealModularity.EllipticConductor.EpsilonExponentProperties) (hR : TotallyRealModularity.EllipticConductor.RamificationGroupProperties) (hQ : TotallyRealModularity.EllipticConductor.Quot) (hA : TotallyRealModularity.EllipticConductor.ArtinConductorInduction₂) : ∀ M, 0 < M →
    ∀ (x : Pt) (N : Fld) (χ : x.Kˣ →* ℂˣ), TotallyRealModularity.EllipticConductor.Lev x N → Continuous χ → TotallyRealModularity.EllipticConductor.Fac x N (chQ x χ) →
      PowTrivialOnUnits x χ M → TotallyRealModularity.EllipticConductor.artin x N (chQ x χ) = WeilDeligneTheory.cond x χ := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih => exact fun hM x N χ hL hc hF ho => artin_chQ_eq_cond_step hE hR hQ hA M hM ih x N χ hL hc hF ho

end TotallyRealModularity.EllipticConductor.InertiaQuotientCharacters.CharacterConductorExponent
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace TotallyRealModularity.EllipticConductor.EpsilonFactorExponent
variable (x : Pt)
theorem isEpsZ : IsEps deligneEpsilon := E.isEps ClassFieldsTheory.deligne41
theorem goodPsi_psi : GoodPsi x (psi x) := (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2
theorem isAddHaarMeasure_selfDual_psi : (sd x (psi x)).IsAddHaarMeasure := (LocalCoefficients.Loc.WeilGroupRankOne.psi.sd x _ (goodPsi_psi x)).1
theorem q_gt : 1 < x.q := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi x).2.2.1
theorem q_pos : (0 : ℝ) < x.q := by have := q_gt x; positivity
theorem residueCard_cast_ne_zero₄ : (x.q : ℂ) ≠ 0 := by have := q_gt x; exact_mod_cast (by omega : x.q ≠ 0)
theorem isCharacter_mul_norm_pow {n θ} (h : IsCh x.k x.P n θ) (s : ℂ) : IsCh x.k x.P n (θ * nrm x.k x.P s) :=
  ((isWeilCharacter_iff.1 h).tw LocalCoefficients.Loc.WeilGroupRankOne.weil (z := s) False.elim).isWeilCharacter₂
theorem mul_nrm_zero (θ : G → ℂ) : θ * nrm x.k x.P 0 = θ := by
  funext g; simp
theorem nrm_addZ (a b : ℂ) : nrm x.k x.P (a + b) = nrm x.k x.P a * nrm x.k x.P b := by
  funext g
  simp only [nrm, Pi.mul_apply]
  rw [← Complex.cpow_add _ _ (residueCard_cast_ne_zero₄ x)]
  congr 1; ring
theorem cpow_real (r : ℝ) (z : ℂ) : (x.q : ℂ) ^ ((r : ℂ) * z) = ((((x.q : ℝ) ^ r : ℝ)) : ℂ) ^ z := by
  rw [← Complex.ofReal_natCast, Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]
theorem epsilonExponent_unique {θ : G → ℂ} {m m' : ℝ} (h : HasEpsilonExponent₄ x θ m) (h' : HasEpsilonExponent₄ x θ m') : m = m' := by
  obtain ⟨c, c0, e⟩ := h
  obtain ⟨c', -, e'⟩ := h'
  have e0 : c = c' := by simpa using (e 0).symm.trans (e' 0)
  subst e0
  have e1 := mul_left_cancel₀ c0 ((e 1).symm.trans (e' 1))
  have r : ∀ t : ℝ, (x.q : ℂ) ^ (-((t : ℂ) * 1)) = (((x.q : ℝ) ^ (-t) : ℝ) : ℂ) := fun t => by
    have := cpow_real x (-t) 1
    rw [Complex.cpow_one] at this
    rw [← this]; congr 1; push_cast; ring
  rw [r, r] at e1
  have e2 := Complex.ofReal_injective e1
  have := (Real.strictMono_rpow_of_base_gt_one (by exact_mod_cast q_gt x : (1 : ℝ) < x.q)).injective e2
  linarith
theorem epsilonExponent_add {n n' : ℕ} {θ θ' : G → ℂ} {m m' : ℝ} (a : IsCh x.k x.P n θ) (a' : IsCh x.k x.P n' θ')
    (h : HasEpsilonExponent₄ x θ m) (h' : HasEpsilonExponent₄ x θ' m') : HasEpsilonExponent₄ x (θ + θ') (m + m') := by
  obtain ⟨c, c0, e⟩ := h
  obtain ⟨c', c0', e'⟩ := h'
  refine ⟨c * c', mul_ne_zero c0 c0', fun s => ?_⟩
  rw [add_mul, isEpsZ.add x _ _ n n' _ _ (goodPsi_psi x) (isAddHaarMeasure_selfDual_psi x) (isCharacter_mul_norm_pow x a s) (isCharacter_mul_norm_pow x a' s), e, e']
  rw [show -(((m + m' : ℝ) : ℂ) * s) = -((m : ℂ) * s) + -((m' : ℂ) * s) by push_cast; ring,
    Complex.cpow_add _ _ (residueCard_cast_ne_zero₄ x)]
  ring
theorem exists_epsilonExponent {n : ℕ} {θ : G → ℂ} (a : IsCh x.k x.P n θ) : ∃ m, HasEpsilonExponent₄ x θ m := by
  obtain ⟨A, a0, hA⟩ := (E.eps' ClassFieldsTheory.deligne41 LocalCoefficients.Loc.WeilGroupRankOne.rc LocalCoefficients.Loc.WeilGroupRankOne.psi trGood).shape x _ _ n θ (goodPsi_psi x) (isAddHaarMeasure_selfDual_psi x) a
  have l0 : 0 < Real.log x.q := Real.log_pos (by exact_mod_cast q_gt x)
  refine ⟨-(Real.log A / Real.log x.q), _, isEpsZ.ne x _ _ n θ (goodPsi_psi x) (isAddHaarMeasure_selfDual_psi x) a, fun s => ?_⟩
  have eA : A = (x.q : ℝ) ^ (Real.log A / Real.log x.q) := by
    rw [Real.rpow_def_of_pos (q_pos x), mul_div_cancel₀ _ l0.ne', Real.exp_log a0]
  rw [hA, show -(((-(Real.log A / Real.log x.q) : ℝ) : ℂ) * s) = ((Real.log A / Real.log x.q : ℝ) : ℂ) * s by
    push_cast; ring, cpow_real, ← eA]
theorem epsilonExponent_mul_nrm {θ : G → ℂ} {m : ℝ} (z : ℂ) (h : HasEpsilonExponent₄ x θ m) : HasEpsilonExponent₄ x (θ * nrm x.k x.P z) m := by
  obtain ⟨c, c0, e⟩ := h
  refine ⟨c * (x.q : ℂ) ^ (-((m : ℂ) * z)), mul_ne_zero c0 fun e =>
    residueCard_cast_ne_zero₄ x ((Complex.cpow_eq_zero_iff _ _).1 e).1, fun s => ?_⟩
  rw [mul_assoc, ← nrm_addZ, e, show -((m : ℂ) * (z + s)) = -((m : ℂ) * z) + -((m : ℂ) * s) by ring,
    Complex.cpow_add _ _ (residueCard_cast_ne_zero₄ x)]
  ring
variable {x}
theorem epsilonExponent_induced {y : Pt} {n : ℕ} {θ : G → ℂ} {m : ℝ} {f : ℕ} (l : x.IsLocalExtension y) (hf : y.q = x.q ^ f)
    (a : IsCh y.k y.P n θ) (h : HasEpsilonExponent₄ y θ m) : HasEpsilonExponent₄ x (induceCharacter x.W y.W θ) (f * m) := by
  obtain ⟨c, c0, e⟩ := h
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  refine ⟨_, isEpsZ.ne x _ _ _ _ (goodPsi_psi x) (isAddHaarMeasure_selfDual_psi x) ((isWeilCharacter_iff.1 a).ind W l).isWeilCharacter₂, fun s => ?_⟩
  have e1 := isEpsZ.ind x y (psi x) (psi y) (sd x (psi x)) (sd y (psi y)) n (θ * nrm y.k y.P s) θ l (goodPsi_psi x)
    (LocalCoefficients.Loc.WeilGroupRankOne.psi.tr x y l) (isAddHaarMeasure_selfDual_psi x) (isAddHaarMeasure_selfDual_psi y) (isCharacter_mul_norm_pow y a s) a
  have e0 : deligneEpsilon y (psi y) (sd y (psi y)) θ = c := by
    have := e 0
    rw [mul_nrm_zero] at this
    simpa using this
  have eq : (y.q : ℂ) ^ (-((m : ℂ) * s)) = (x.q : ℂ) ^ (-(((f * m : ℝ) : ℂ) * s)) := by
    rw [show -(((f * m : ℝ) : ℂ) * s) = ((f : ℝ) : ℂ) * (-((m : ℂ) * s)) by push_cast; ring, cpow_real,
      Real.rpow_natCast, hf]
    push_cast
    rfl
  rw [E.induceCharacter_mul_norm l a, e s, e0, eq] at e1
  exact mul_right_cancel₀ c0 (by linear_combination e1)
variable (x)
theorem epsilonExponent_chQ (χ : x.Kˣ →* ℂˣ) (h : Continuous χ) : HasEpsilonExponent₄ x (chQ x χ) ((cond x χ : ℝ) + (nPsi x (psi x) : ℝ)) := by
  have D := isEpsZ
  have R := LocalCoefficients.Loc.WeilGroupRankOne.rc
  have t0 := D.ne x _ _ 1 (chQ x χ) (goodPsi_psi x) (isAddHaarMeasure_selfDual_psi x) ((R.ch1 x _).2 ⟨χ, h, rfl⟩)
  rw [D.one x _ _ χ (goodPsi_psi x) (isAddHaarMeasure_selfDual_psi x) h] at t0
  refine ⟨_, t0, fun s => ?_⟩
  rw [← E.character_mul_normQuasicharacter R, D.one x _ _ _ (goodPsi_psi x) (isAddHaarMeasure_selfDual_psi x) (h.mul (E.continuous_normQuasicharacter s)), E.tate_mul_normQuasicharacter]
  congr 1
  rw [show -((((cond x χ : ℝ) + (nPsi x (psi x) : ℝ) : ℝ) : ℂ) * s) =
    ((-((cond x χ : ℝ) + (nPsi x (psi x) : ℝ)) : ℝ) : ℂ) * s by push_cast; ring, cpow_real, ← Real.rpow_intCast]
  push_cast
  rfl
end TotallyRealModularity.EllipticConductor.EpsilonFactorExponent
namespace TotallyRealModularity.EllipticConductor
theorem epsF : EpsilonExponentProperties where
  uniq x _ _ _ h h' := EpsilonFactorExponent.epsilonExponent_unique x h h'
  add x _ _ _ _ _ _ a a' h h' := EpsilonFactorExponent.epsilonExponent_add x a a' h h'
  exi x _ _ a := EpsilonFactorExponent.exists_epsilonExponent x a
  twist x _ _ z h := EpsilonFactorExponent.epsilonExponent_mul_nrm x z h
  ind _ _ _ _ _ _ l hf a h := EpsilonFactorExponent.epsilonExponent_induced l hf a h
  one x χ h := EpsilonFactorExponent.epsilonExponent_chQ x χ h
end TotallyRealModularity.EllipticConductor
end
end
section
open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh ch Smooth Mat)
noncomputable section
namespace TotallyRealModularity.EllipticConductor.FixedSubspaceFiniteness.ArtinConductorLevel
open TotallyRealModularity.EllipticConductor.FixedSubspaceFiniteness.ArtinConductorInduction
variable {l : ℕ} [Fact l.Prime]
theorem val_one (m : ℤ_[l]) : (PadicInt.toZModPow 1 m).val = (PadicInt.toZMod m).val := by
  set y := (PadicInt.toZMod m).val with hy
  have h0 : PadicInt.toZMod (m - (y : ℤ_[l])) = 0 := by
    rw [map_sub, map_natCast, hy, ZMod.natCast_zmod_val, sub_self]
  have h1 : m - (y : ℤ_[l]) ∈ RingHom.ker (PadicInt.toZModPow (p := l) 1) := by
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    exact h0
  have h2 : PadicInt.toZModPow 1 m = (y : ZMod (l ^ 1)) := by
    have := RingHom.mem_ker.1 h1
    rwa [map_sub, map_natCast, sub_eq_zero] at this
  rw [h2, ZMod.val_natCast, pow_one]
  exact Nat.mod_eq_of_lt (ZMod.val_lt _)
theorem zmod_dvd {m : ℤ_[l]} (h : (l : ℤ_[l]) ^ 1 ∣ m) : PadicInt.toZMod m = 0 := by
  have : m ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    simpa using h
  exact this
def cIota (ι : Ql l ≃+* ℂ) : ℤ_[l] →+* ℂ := (ι : Ql l →+* ℂ).comp ((algebraMap (Ol l) (Ql l)).comp (EllipticTateModule.zO l))
theorem cc_inj (ι : Ql l ≃+* ℂ) : Function.Injective (cIota ι) := fun a b h => by
  have h1 : algebraMap ℚ_[l] (Ql l) a = algebraMap ℚ_[l] (Ql l) b := ι.injective h
  exact Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective h1)
variable {k : Fld} [FiniteDimensional ℚ k] {P : Ideal Zb} [P.IsMaximal]
def inertiaRepModL (ρ : Rep 2 ℤ_[l]) (h : IsHom (Gal k) ρ) : LocalInertiaGroup k P →* GL (Fin 2) (ZMod l) :=
  MonoidHom.mk' (fun g => EllipticTateModule.md ρ g) fun a b => by
    show EllipticTateModule.md ρ ((a : G) * b) = _
    simp [EllipticTateModule.md, h a a.2.2 b b.2.2, map_mul]
omit [FiniteDimensional ℚ k] [P.IsMaximal] in
theorem inertiaRepModL_apply (ρ : Rep 2 ℤ_[l]) (h : IsHom (Gal k) ρ) (g : LocalInertiaGroup k P) (a b : Fin 2) :
    (inertiaRepModL ρ h g).val a b = PadicInt.toZMod ((ρ g).val a b) := rfl
def inertiaRepComplex (r : WeilDeligneTheory.WW k P →* Mat 2 ℂ) : LocalInertiaGroup k P →* GL (Fin 2) ℂ :=
  MonoidHom.toHomUnits (r.comp (Subgroup.inclusion WeilDeligneTheory.localInertiaGroup_le_weilGroup))
theorem rc_tr (r : WeilDeligneTheory.WW k P →* Mat 2 ℂ) (g : LocalInertiaGroup k P) : (inertiaRepComplex r g).val.trace = ch r g := by
  have : (g : G) ∈ WeilDeligneTheory.WW k P := WeilDeligneTheory.localInertiaGroup_le_weilGroup g.2
  simp only [ch, WeilDeligneTheory.subgroupExtendByZero₃, this, dif_pos]
  rfl
omit [FiniteDimensional ℚ k] [P.IsMaximal] in
theorem hom_inv {ρ : Rep 2 ℤ_[l]} (h : IsHom (Gal k) ρ) {g : G} (hg : g ∈ Gal k) : (ρ g⁻¹)⁻¹ = ρ g := by
  have h1 : ρ 1 = 1 := by
    have := h 1 (one_mem _) 1 (one_mem _)
    simpa using this
  have h2 := h g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, h1] at h2
  exact inv_eq_of_mul_eq_one_left h2.symm
omit [FiniteDimensional ℚ k] [P.IsMaximal] in
theorem trace_dual_inv_eq_cIota_trace (ι : Ql l ≃+* ℂ) {ρ : Rep 2 ℤ_[l]} (h : IsHom (Gal k) ρ) {g : G} (hg : g ∈ Gal k) :
    ι (gen (EllipticTateModule.du ρ) g⁻¹).val.trace = cIota ι (ρ g).val.trace := by
  have e := hom_inv h hg
  simp only [gen, EllipticTateModule.du, e, Matrix.trace_fin_two, cIota]
  simp [Matrix.GeneralLinearGroup.map]
theorem prime_of {P : Ideal Zb} (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have := hP
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  refine ⟨p, hp, ?_⟩
  have : (p : ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
  simpa [Ideal.mem_comap] using this
theorem level (tx : EllipticTateModule.T.TateModuleExistence) (rf : RamificationGroupProperties) (x : Pt) (N : Fld) (W : WeierstrassCurve Qb) (l : ℕ) [Fact l.Prime] (e)
    (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ) (θ : G → ℂ) (hN : Lev x N) (hl2 : l ≠ 2) (hlP : (l : Zb) ∉ x.P)
    (hO : EllipticTateModule.IsEllipticCurveOver x.k W) (hT : EllipticTateModule.Tate x.k W e ρ) (htf : EllipticTateModule.tf x.k W l ≤ N) (hC : IsCh x.k x.P 2 θ) (hF : Fac x N θ)
    (hθ : ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = ι (gen (EllipticTateModule.du ρ) g).val.trace) (i : ℕ) : ∃ d : ℕ, d ≤ 2 ∧
      Nat.log l (Nat.card {Q : EllipticTateModule.Pt W | l • Q = 0 ∧ ∀ g ∈ LocalInertiaGroup x.k x.P, InRam N x.P (i + 1) g → EllipticTateModule.act W g Q = Q}) = d ∧
      ∑ᶠ g ∈ {g : InertiaQuotientGroup x N | InRam N x.P (i + 1) g.out}, θ g.out =
        Nat.card {g : InertiaQuotientGroup x N | InRam N x.P (i + 1) g.out} * d := by
  have := x.max
  obtain ⟨ad, mu, o1, -, tl⟩ := tx x.k W hO
  obtain ⟨hρ, -, h3, -⟩ := (tl l).2 e ρ hT
  obtain ⟨r, sm, rfl⟩ := hC
  have hl : 2 < l := (Fact.out : l.Prime).two_le.lt_of_ne' hl2
  obtain ⟨p, hp, hpP⟩ := prime_of x.max
  have hpl : p ≠ l := by
    rintro rfl
    exact hlP hpP
  have := Fact.mk hp
  have hJn : ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)).Normal := ⟨fun n hn g => Subgroup.mem_subgroupOf.2
    (hN.2.2 g g.2.2 n (Subgroup.mem_subgroupOf.1 hn))⟩
  have : (Gal N).FiniteIndex := WeilDeligneTheory.gal_fi hN.1
  obtain ⟨H, hH, hJH, -⟩ := rf.grp x N (i + 1) hN
  obtain ⟨c, hc⟩ := rf.pGroup₂ x N p hN hp hpP
  have hJHs : (Gal N).subgroupOf (LocalInertiaGroup x.k x.P) ≤ H.subgroupOf (LocalInertiaGroup x.k x.P) := fun g hg =>
    Subgroup.mem_subgroupOf.2 (hJH ⟨g.2, Subgroup.mem_subgroupOf.1 hg⟩)
  have hpow : ∀ h ∈ H.subgroupOf (LocalInertiaGroup x.k x.P), h ^ p ^ c ∈ (Gal N).subgroupOf (LocalInertiaGroup x.k x.P) := fun h hh =>
    Subgroup.mem_subgroupOf.2 (hc h h.2 (rf.mono _ _ _ _ _ (by omega) ((hH _).1 (Subgroup.mem_subgroupOf.1 hh)).2))
  have hJc : ∀ g ∈ (Gal N).subgroupOf (LocalInertiaGroup x.k x.P), inertiaRepComplex r g = 1 := by
    intro g hg
    obtain ⟨N', fd, hN'⟩ := sm
    have : (Gal N').FiniteIndex := WeilDeligneTheory.gal_fi fd
    exact triv_of_trace ((inertiaRepComplex r).comp ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)).subtype)
      (((Gal N').subgroupOf (LocalInertiaGroup x.k x.P)).subgroupOf ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)))
      (fun u hu => Units.ext (hN' ⟨u.1.1, WeilDeligneTheory.localInertiaGroup_le_weilGroup u.1.2⟩ u.1.2
        (Subgroup.mem_subgroupOf.1 (Subgroup.mem_subgroupOf.1 hu))))
      (fun t => by
        have := hF 1 (one_mem _) t.1 ⟨t.1.2, Subgroup.mem_subgroupOf.1 t.2⟩
        rw [one_mul] at this
        rw [MonoidHom.comp_apply, rc_tr]
        refine this.trans ?_
        simp only [ch, WeilDeligneTheory.subgroupExtendByZero₃, one_mem, dif_pos]
        show Matrix.trace (r 1) = 2
        simp) ⟨g, hg⟩
  have hJl : ∀ g ∈ (Gal N).subgroupOf (LocalInertiaGroup x.k x.P), inertiaRepModL ρ hρ g = 1 := by
    intro g hg
    have m1 : (g : G) ∈ Gal (EllipticTateModule.tf x.k W (l ^ 1)) := by
      rw [pow_one]
      exact fun z => (Subgroup.mem_subgroupOf.1 hg) ⟨z.1, htf z.2⟩
    have m2 := (h3 1 g g.2.2).1 m1
    refine Units.ext (Matrix.ext fun a b => ?_)
    have := zmod_dvd (m2 a b)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    refine this.trans ?_
    simp [Matrix.one_apply]
  have key := assemble ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)) hl hpl (inertiaRepComplex r) (inertiaRepModL ρ hρ) (fun g => (ρ g).val.trace) (cIota ι)
    (cc_inj ι) (fun g => by
      rw [rc_tr]
      exact ((hθ _ (inv_mem g.2)).trans (trace_dual_inv_eq_cIota_trace ι hρ g.2.2)).symm) (fun g => by
      simp [inertiaRepModL, EllipticTateModule.md, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.map]) hJc hJl (H.subgroupOf (LocalInertiaGroup x.k x.P)) hJHs c hpow
  have h0 : ∀ i, l • e 1 i = 0 := fun i => by
    have := hT.1.succ 0 i
    rw [hT.1.zero] at this
    exact this
  have tc := tor_card (e 1) h0 (fun P hP => hT.1.span 1 P (by simpa using hP))
    (fun c h i => by simpa using hT.1.free 1 c h i) (ι := H.subgroupOf (LocalInertiaGroup x.k x.P))
    (fun h => AddMonoidHom.mk' (EllipticTateModule.act W h.1) (ad _ h.1.2.2)) (fun h => (inertiaRepModL (k := x.k) (P := x.P) ρ hρ h.1).val)
    (fun h j => by
      have := hT.2 _ h.1.2.2 1 j
      simp only [val_one] at this
      simp only [inertiaRepModL_apply, AddMonoidHom.mk'_apply]
      exact this)
  refine ⟨Module.finrank (ZMod l) (commonFixedVectors fun h : H.subgroupOf (LocalInertiaGroup x.k x.P) => (inertiaRepModL (k := x.k) (P := x.P) ρ hρ h.1).val),
    fin_le _, ?_, ?_⟩
  · have : Nat.card {Q : EllipticTateModule.Pt W | l • Q = 0 ∧ ∀ g ∈ LocalInertiaGroup x.k x.P, InRam N x.P (i + 1) g → EllipticTateModule.act W g Q = Q} =
        Nat.card {Q : EllipticTateModule.Pt W // l • Q = 0 ∧ ∀ s : H.subgroupOf (LocalInertiaGroup x.k x.P), EllipticTateModule.act W s.1 Q = Q} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun Q => and_congr_right fun _ => ⟨fun h s => ?_, fun h g hg hr => ?_⟩)
      · exact h _ s.1.2 ((hH _).1 (Subgroup.mem_subgroupOf.1 s.2)).2
      · exact h ⟨⟨g, hg⟩, Subgroup.mem_subgroupOf.2 ((hH _).2 ⟨hg, hr⟩)⟩
    rw [this]
    exact (congrArg (Nat.log l) tc).trans (Nat.log_pow (Fact.out : l.Prime).one_lt _)
  · have es : {a : InertiaQuotientGroup x N | a.out ∈ H.subgroupOf (LocalInertiaGroup x.k x.P)} = {g : InertiaQuotientGroup x N | InRam N x.P (i + 1) g.out} := by
      ext a
      exact Subgroup.mem_subgroupOf.trans ((hH _).trans (and_iff_right a.out.2))
    rw [← es]
    simpa only [rc_tr] using key
end TotallyRealModularity.EllipticConductor.FixedSubspaceFiniteness.ArtinConductorLevel
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh ch)
noncomputable section
namespace TotallyRealModularity.EllipticConductor
namespace FixedSubspaceFiniteness.FinsumConstSub
theorem sum_sub {α : Type} [Finite α] (A : Set α) (f : α → ℂ) (c : ℂ) :
    ∑ᶠ g ∈ A, (c - f g) = Nat.card A * c - ∑ᶠ g ∈ A, f g := by
  have hf := Set.toFinite A
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card A hf]
end FixedSubspaceFiniteness.FinsumConstSub
open FixedSubspaceFiniteness.FinsumConstSub in
theorem cntOf (tx : EllipticTateModule.T.TateModuleExistence) : CntOf := by
  intro rf x N W l _ e ρ ι θ hN hl2 hlP hO hT htf hC hF hθ hs
  have : (Gal N).FiniteIndex := WeilDeligneTheory.gal_fi hN.1
  have hfin : Finite (InertiaQuotientGroup x N) := inferInstance
  have hc0 : (Nat.card (InertiaQuotientGroup x N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have t1 : θ 1 = 2 := by
    obtain ⟨r, -, rfl⟩ := hC
    simp only [ch, WeilDeligneTheory.subgroupExtendByZero₃, one_mem, dif_pos]
    show Matrix.trace (r 1) = 2
    simp
  obtain ⟨b, hb⟩ := rf.fin x N hN
  let S : ℕ → ℂ := fun i => (∑ᶠ g ∈ {g : InertiaQuotientGroup x N | InRam N x.P i g.out}, (θ 1 - θ g.out)) / Nat.card (InertiaQuotientGroup x N)
  let T : ℕ → ℚ := fun i => (Nat.card {g : InertiaQuotientGroup x N | InRam N x.P (i + 1) g.out} : ℚ) / Nat.card (InertiaQuotientGroup x N) *
    (2 - Nat.log l (Nat.card {Q : EllipticTateModule.Pt W | l • Q = 0 ∧ ∀ g ∈ LocalInertiaGroup x.k x.P, InRam N x.P (i + 1) g → EllipticTateModule.act W g Q = Q}))
  have hS0 : S 0 = 2 := by
    have e1 : {g : InertiaQuotientGroup x N | InRam N x.P 0 g.out} = Set.univ :=
      Set.eq_univ_of_forall fun g => rf.zero x N hN _ g.out.2
    simp only [S]
    rw [e1, sum_sub, finsum_mem_univ, hs, Nat.card_coe_set_eq, Set.ncard_univ, t1]
    field_simp
    simp
  have hSb : ∀ i, b ≤ i → S i = 0 := fun i hi => by
    have : Set.EqOn (fun g : InertiaQuotientGroup x N => θ 1 - θ g.out) 0 {g : InertiaQuotientGroup x N | InRam N x.P i g.out} := fun g hg => by
      have m := hb _ g.out.2 (rf.mono _ _ _ _ _ hi hg)
      have := hF 1 (one_mem _) g.out ⟨g.out.2, m⟩
      rw [one_mul] at this
      simp [this]
    simp only [S]
    rw [finsum_mem_of_eqOn_zero this, zero_div]
  have hlv := FixedSubspaceFiniteness.ArtinConductorLevel.level tx rf x N W l e ρ ι θ hN hl2 hlP hO hT htf hC hF hθ
  have hS1 : ∀ i, S (i + 1) = (T i : ℂ) := fun i => by
    obtain ⟨d, -, h2, h3⟩ := hlv i
    simp only [S, T]
    rw [sum_sub, h3, t1, h2]
    push_cast
    ring
  have hT0 : ∀ i, b ≤ i → T i = 0 := fun i hi => by
    have := hS1 i
    rw [hSb _ (by omega)] at this
    exact_mod_cast this.symm
  have e1 : artin x N θ = ∑ᶠ i, S i := rf.sum x N θ hN hF
  have e2 : ∑ᶠ i, S i = ∑ i ∈ Finset.range (b + 1), S i :=
    finsum_eq_sum_of_support_subset _ fun i hi => by
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra h
      exact hi (hSb i (by omega))
  have e3 : torsionSwanConductor x N W l = ∑ i ∈ Finset.range b, T i :=
    finsum_eq_sum_of_support_subset _ fun i hi => by
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra h
      exact hi (hT0 i (by omega))
  refine ⟨?_, finsum_nonneg fun i => ?_⟩
  · rw [e1, e2, Finset.sum_range_succ', hS0, e3]
    simp only [hS1]
    push_cast
    ring
  · obtain ⟨d, hd, h2, -⟩ := hlv i
    rw [h2]
    have : (d : ℚ) ≤ 2 := by exact_mod_cast hd
    exact mul_nonneg (by positivity) (by linarith)
end TotallyRealModularity.EllipticConductor
end
end
