import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.PolarisationOfTwists
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystemTheorems
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CyclotomicCyclicStep
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

lemma ex_over {l : ℕ} (lp : l.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P := by
  have pr : (Ideal.span {(l : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast lp.ne_zero)).2 (Nat.prime_iff_prime_int.1 lp)
  obtain ⟨Q, -, qp, qc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(l : ℤ)}) (⊥ : Ideal Zb) (by
    intro x hx
    have : (x : Zb) = 0 := by simpa using hx
    have x0 : x = 0 := by exact_mod_cast this
    simp [x0])
  have lQ : (l : Zb) ∈ Q := by
    have : (l : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := qc ▸ Ideal.subset_span rfl
    simpa using this
  have mx : (Ideal.span {(l : ℤ)}).IsMaximal := pr.isMaximal (by
    simpa using (by exact_mod_cast lp.ne_zero : (l : ℤ) ≠ 0))
  exact ⟨Q, CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q (qc ▸ mx), lQ⟩

lemma c1_one {q : ℕ} [Fact q.Prime] {θ : G → (Ol q)ˣ} {g : G} (h : c1 θ g = 1) : θ g = 1 := by
  have := congrArg (fun X : GL (Fin 1) (Ol q) => X.val 0 0) h
  simp [TensorProductLifting.dg] at this
  exact this

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

def chi (ψl : G → (Ol l)ˣ) (η' : G → (kl l)ˣ) : G → (Ol l)ˣ := fun g => (ψl g)⁻¹ * CharacterTwistImage.teichmullerUnitLift l (η' g)

structure B0 (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ)
    (L : Fld) [NumberField L] (c : Qb) (D : Set (Ideal Zb)) (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ)
    (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (m : ℕ) (c₁ τ₁ : Zb)
    (B : Finset ℕ) : Prop where
  sw : ChangeOfPrimeHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c D r ψp ψl
  rs : ResOut N L D p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η'
  m0 : 0 < m
  ml : ¬ l ∣ m
  hc : (c₁ : Qb) = c * (m : Qb) ^ N
  hτ : (τ₁ : Qb) = τ * m
  lB : l ∈ B
  pB : p ∈ B
  DegreeMemBadSet : N ∈ B
  NotOffOfMem : ∀ P ∈ D, ¬ Off B P
  off : ∀ P : Ideal Zb, P.IsMaximal → Off B P → c₁ ∉ P ∧ τ₁ ^ N - c₁ ∉ P ∧ Unram L P (c1 ψp) ∧ Unram L P (c1 ψl) ∧
    (∀ φ, IsFrob L P φ → ιp ((ψp φ⁻¹ : Ol p) : Ql p) = ιl ((ψl φ⁻¹ : Ol l) : Ql l)) ∧
    ∀ g ∈ Ine P ⊓ Gal (Lp ⊔ L), CharacterTwistImage.teichmullerUnitLift l (η' g) = 1

namespace B0
variable (b : B0 ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B)
include b

lemma fL : Fd (Lp ⊔ L) := hg.fd_tr b.sw.fd b.rs.tr
lemma lp : l.Prime := Fact.out
lemma N0 : 0 < N := b.sw.prime.pos

lemma τne : τ ^ N ≠ c := by
  obtain ⟨P, hP, hl⟩ := ex_over b.lp
  exact sub_ne_zero.1 (b.rs.good P hP hl).2.1

variable {k : Fld} (fk : Fd k) (lk : Lp ⊔ L ≤ k)
include fk lk
lemma fd : FiniteDimensional ℚ k := fk.1.fd
lemma k0 : K0 N n u ≤ k := b.sw.k0.trans (le_sup_right.trans lk)
lemma const_mem_plusField : c ∈ kp k := mh1.maximalReal_mono (le_sup_right.trans lk) b.sw.const_mem_plusField
lemma τkp : τ ∈ kp k := hf.totallyReal_le_maximalRealSubfield b.rs.tr (le_sup_left.trans lk) b.rs.mem
lemma ck : c ∈ k := (inf_le_left : kp k ≤ k) (b.const_mem_plusField fk lk)
lemma τk : τ ∈ k := (inf_le_left : kp k ≤ k) (b.τkp fk lk)
lemma z0 : (0 : Qb) ^ N ≠ c := by
  rw [zero_pow b.N0.ne']
  exact b.sw.c0.symm

lemma rl : IsRep (Gal k) (Fl.R c τ) := Fl.rep k c τ (b.fd fk lk) (b.k0 fk lk) (b.ck fk lk) (b.τk fk lk) b.sw.c0 b.τne
lemma r0 : IsRep (Gal k) (Fl.R c 0) :=
  Fl.rep k c 0 (b.fd fk lk) (b.k0 fk lk) (b.ck fk lk) (zero_mem _) b.sw.c0 (b.z0 fk lk)
lemma isCharacter_inv₃ : TensorProductLifting.IsCh (Gal k) fun g => (ψl g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk))))
lemma isConjDualFiniteOrderChar_teichmuller_belowTower : IsConjDualFiniteOrderChar k fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) := CharacterTwistImage.isConjDualFiniteOrderChar_mono b.fL fk lk (CharacterTwistImage.cd_teichmullerUnitLift b.rs.cdL)
lemma chη : TensorProductLifting.IsCh (Gal k) fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) :=
  CharacterTwistImage.isCh_of_isHom_of_sm (b.isConjDualFiniteOrderChar_teichmuller_belowTower fk lk).hom (b.isConjDualFiniteOrderChar_teichmuller_belowTower fk lk).sm
lemma isCharacter_chi_belowTower : TensorProductLifting.IsCh (Gal k) (chi ψl η') := WeilDeligneTheory.A.isWeilCharacter_mul (b.isCharacter_inv₃ fk lk) (b.chη fk lk)

lemma rVl : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.rl fk lk) (b.isCharacter_inv₃ fk lk)
lemma rW : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_inv₃ fk lk)
lemma rR : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_chi_belowTower fk lk)
lemma out_L {s : G} (hs : s ∈ Gal (kp k)) (sn : s ∉ Gal k) : s ∈ Gal (kp L) ∧ s ∉ Gal L :=
  ⟨Gal_anti (mh1.maximalReal_mono (le_sup_right.trans lk)) hs, fun z => sn (BrauerDescentCMFields.cm_key b.sw.fd fk (le_sup_right.trans lk) ⟨hs, z⟩)⟩

lemma polarised_twist_at_l : Pol (kp k) k (eps l) (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :=
  pol_psi Fl b.sw.par b.sw.prime fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (b.τkp fk lk) b.sw.c0 b.τne
    (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.ψcd s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
lemma polarised_twisted_fermatFibre : Pol (kp k) k (eps l) (gen (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have h := pol_psi Fl (τ := 0) b.sw.par b.sw.prime fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (zero_mem _) b.sw.c0 (b.z0 fk lk)
    (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.ψcd s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
  have := CharacterTwistImage.pol_tw (b.isConjDualFiniteOrderChar_teichmuller_belowTower fk lk) h
  rwa [CharacterTwistImage.tw_tw] at this

end B0
end ClearedFamilyPolarisation

open AutomorphicRepresentationsGL (Cusp)
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

lemma not_mem_mul {P : Ideal Zb} [P.IsPrime] {y w : Zb} {x : Qb} (hx : UnitAt P x) (e : (y : Qb) = x * (w : Qb))
    (hw : w ∉ P) : y ∉ P := fun m => by
  obtain ⟨x0, -, a, b, bP, e2⟩ := hx
  have e2' : x⁻¹ * algebraMap Zb Qb b = algebraMap Zb Qb a := e2
  have e' : algebraMap Zb Qb y = x * algebraMap Zb Qb w := e
  have : y * a = b * w := by
    apply RingOfIntegers.coe_injective (K := Qb)
    show algebraMap Zb Qb (y * a) = algebraMap Zb Qb (b * w)
    rw [map_mul, map_mul, ← e2', e']
    field_simp
  have h : b * w ∈ P := this ▸ P.mul_mem_right a m
  exact (Ideal.IsPrime.mem_or_mem inferInstance h).elim bP hw

lemma not_mem_nat {P : Ideal Zb} (hP : P.IsMaximal) {l m : ℕ} (lp : l.Prime) (hl : (l : Zb) ∈ P) (hm : ¬ l ∣ m) :
    (m : Zb) ∉ P := fun z => by
  have c : IsCoprime (l : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd lp).2 hm)
  obtain ⟨a, b, e⟩ := c.map (Int.castRingHom Zb)
  have : (1 : Zb) ∈ P := by
    rw [← e]
    exact P.add_mem (P.mul_mem_left _ (by simpa using hl)) (P.mul_mem_left _ (by simpa using z))
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

namespace B0
variable (b : B0 ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B)
include b

lemma modulus_cast_ne_zero_belowTower : (m : Qb) ≠ 0 := by exact_mod_cast b.m0.ne'
lemma c₁ne : (c₁ : Qb) ≠ 0 := by
  rw [b.hc]
  exact mul_ne_zero b.sw.c0 (pow_ne_zero _ b.modulus_cast_ne_zero_belowTower)
lemma e₁ : (((τ₁ ^ N - c₁ : Zb)) : Qb) = (τ ^ N - c) * (((m : Zb) ^ N : Zb) : Qb) := by
  show algebraMap Zb Qb _ = _ * algebraMap Zb Qb _
  have h1 : algebraMap Zb Qb τ₁ = τ * m := b.hτ
  have h2 : algebraMap Zb Qb c₁ = c * (m : Qb) ^ N := b.hc
  simp only [map_sub, map_pow, map_natCast, h1, h2]
  ring
lemma atl {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : c₁ ∉ P ∧ τ₁ ^ N - c₁ ∉ P := by
  have mP := not_mem_nat hP b.lp hl b.ml
  have wP : (m : Zb) ^ N ∉ P := fun z => mP (hP.isPrime.mem_of_pow_mem _ z)
  have := hP.isPrime
  refine ⟨not_mem_mul (b.sw.cl P hP hl) ?_ wP, not_mem_mul (b.rs.good P hP hl).2 b.e₁ wP⟩
  show _ = c * algebraMap Zb Qb _
  rw [map_pow, map_natCast]
  exact b.hc

lemma neg_c {P : Ideal Zb} (h : c₁ ∉ P) : (0 : Zb) ^ N - c₁ ∉ P := by
  rw [zero_pow b.N0.ne', zero_sub]
  exact fun z => h (by simpa using P.neg_mem z)
lemma hz : (((0 : Zb)) : Qb) = 0 * (m : Qb) := by simp

end B0

structure Top (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ)
    (L : Fld) [NumberField L] (c : Qb) (D : Set (Ideal Zb)) (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ)
    (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (m : ℕ) (c₁ τ₁ : Zb)
    (B : Finset ℕ) (K : Fld) : Prop where
  b : B0 ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B
  twr : FieldTower₃ (Lp ⊔ L) K
  fd : Fd K
  kD : ∀ P ∈ D, Spl K P ∧ loc K P = loc (Lp ⊔ L) P
  kO : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧ loc K P = loc (Lp ⊔ L) P
  kU : ∀ P ∈ RemainingBadPlaces l D B, Spl K P ∧ loc K P ≤ Gal (cyc (l * p * N)) ∧
    (∀ g ∈ loc K P, red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) g = 1) ∧ ∀ x ∈ Ine P ⊓ Gal K,
      IsNilpotent ((gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) x).val - 1) ∧
      IsNilpotent ((gen (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) x).val - 1)

namespace Top
variable {K : Fld} (t : Top ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B K)
include t

lemma lk : Lp ⊔ L ≤ K := mh1.le_of_fieldTower₃ t.twr
lemma baseField_le_towerField : L ≤ K := le_sup_right.trans t.lk
lemma fK : FiniteDimensional ℚ K := t.fd.1.fd
lemma dvK : IsSplitPlaceSetAwayFromEll l K D := CharacterTwistImage.divisionPlaces_of_le t.b.sw.fd t.fd t.baseField_le_towerField t.b.sw.dvl
lemma two : Two D ∅ := t.b.sw.dgp.2.1

lemma loD {P : Ideal Zb} (hP : P ∈ D) : loc L P ≤ loc (Lp ⊔ L) P := fun g hg => by
  have h1 : g ∈ loc (kp L) P := ⟨hg.1, Gal_anti inf_le_left hg.2⟩
  exact ⟨hg.1, Gal_sup Lp L ▸ ⟨t.b.rs.splD P hP h1, hg.2⟩⟩
lemma decomposition_le_gal {P : Ideal Zb} (hP : P ∈ D) : loc L P ≤ Gal K := fun g hg => by
  have := t.loD hP hg
  rw [← (t.kD P hP).2] at this
  exact this.2

lemma decl {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : Dec P ≤ Gal K := fun g hg => by
  have h0 := t.b.sw.lsplit P hP hl hg
  have h1 : g ∈ Gal Lp := t.b.rs.splL P hP hl ⟨hg, Gal_anti inf_le_left h0⟩
  have : g ∈ loc (Lp ⊔ L) P := ⟨hg, Gal_sup Lp L ▸ ⟨h1, h0⟩⟩
  rw [← (t.kO P hP hl).2] at this
  exact this.2

lemma omD {P : Ideal Zb} (hP : P.IsMaximal) (h : P ∈ D ∨ (l : Zb) ∈ P) {g : G} (hg : g ∈ loc (Lp ⊔ L) P) :
    CharacterTwistImage.teichmullerUnitLift l (η' g) = 1 := by
  rw [t.b.rs.trivL P hP h g hg, map_one]

lemma twistChar_eq_one_on_inertia {P : Ideal Zb} (hP : P ∈ D) {g : G} (hg : g ∈ Ine P ⊓ Gal K) : chi ψl η' g = 1 := by
  have h1 := c1_one ((t.b.sw.ψD P hP).2 g ⟨hg.1, Gal_anti t.baseField_le_towerField hg.2⟩)
  have h2 := t.omD (t.dvK.max P hP) (.inl hP) (g := g) ⟨Ine_le_Dec P hg.1, Gal_anti t.lk hg.2⟩
  simp [chi, h1, h2]

end Top
end ClearedFamilyPolarisation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

namespace B0
variable (b : B0 ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B)
include b

lemma o_l {P : Ideal Zb} (o : Off B P) : (l : Zb) ∉ P := o l b.lB b.lp
lemma o_N {P : Ideal Zb} (o : Off B P) : (N : Zb) ∉ P := o N b.DegreeMemBadSet b.sw.prime

lemma uVl {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := fun g hg => by
  obtain ⟨h0, h1, -, u2, -⟩ := b.off P hP o
  have fk := b.fL
  have e : (ψl g)⁻¹ = 1 := by rw [c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), inv_one]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fl (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (b.τk fk le_rfl) b.m0 b.hc b.hτ hP (b.o_l o) (b.o_N o) h0 h1 g hg

lemma uR {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := fun g hg => by
  obtain ⟨h0, -, -, u2, -, u3⟩ := b.off P hP o
  have fk := b.fL
  have e : chi ψl η' g = 1 := by simp [chi, c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), u3 g hg]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fl (τ := 0) (τ₁ := 0) (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (zero_mem _) b.m0 b.hc b.hz hP (b.o_l o) (b.o_N o) h0 (b.neg_c h0) g hg

end B0

namespace Top
variable {K : Fld} (t : Top ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B K)
include t

lemma exW : ∃ W : Rep n (Ol l), Iso (Gal (Lp ⊔ L)) W (Fl.R c 0) ∧
    ∀ g ∈ Gal (Lp ⊔ L) ⊓ Gal (cyc N), ∀ a b, a ≠ b → (W g).val a b = 0 := by
  have fk := t.b.fL
  have := mt1.nf fk
  obtain ⟨P₀, h0, -⟩ := id t.two
  have hP := t.dvK.max P₀ h0
  have := hP.isPrime
  have := hP
  have fd := t.b.fd fk le_rfl
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob (Lp ⊔ L) P₀
  have od : orderOf (GaloisComparison.qq (Lp ⊔ L) P₀ : ZMod N) = n := by
    rw [mh1.residueCard_eq_of_split₂ le_sup_right hP (fun g hg => (t.loD h0 hg).2)]
    exact (t.b.sw.tyW P₀ h0).2.2.2.2.2.choose_spec.2.2.1
  exact fermatFibre_conj_diagonal_on_cyclotomic Fl t.b.sw.par t.b.sw.prime fd (t.b.k0 fk le_rfl) (t.b.ck fk le_rfl) t.b.sw.c0 (t.b.sw.dN P₀ h0) hφ od

lemma loc_le_gal_cyclotomic_of_remainingBadPlaces {P : Ideal Zb} (hU : P ∈ RemainingBadPlaces l D B) : loc K P ≤ Gal (cyc N) := fun g hg =>
  mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 ((t.kU P hU).2.1 hg) z (by rw [mul_comm, pow_mul, hz, one_pow])
lemma localGroup_le_cyclotomic {P : Ideal Zb} (hU : P ∈ RemainingBadPlaces l D B) : loc K P ≤ Gal (cyc l) := fun g hg =>
  mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 ((t.kU P hU).2.1 hg) z (by rw [mul_assoc, pow_mul, hz, one_pow])
lemma uR {P : Ideal Zb} (hP : P.IsMaximal) (nD : P ∉ D) (nl : (l : Zb) ∉ P) :
    Unram K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := fun x hx => by
  by_cases o : Off B P
  · exact t.b.uR hP o x ⟨hx.1, Gal_anti t.lk hx.2⟩
  · have hU : P ∈ RemainingBadPlaces l D B := ⟨hP, o, nD, nl⟩
    obtain ⟨W, iW, dW⟩ := t.exW
    have xl : x ∈ loc K P := ⟨Ine_le_Dec P hx.1, hx.2⟩
    have xL : x ∈ Gal (Lp ⊔ L) := Gal_anti t.lk hx.2
    refine one_of_diag (CharacterTwistImage.iso_tw (chi ψl η') iW) xL (fun a b h => ?_) ((t.kU P hU).2.2.2 x hx).2
    rw [CharacterTwistImage.tw_val, Matrix.smul_apply, dW x ⟨xL, t.loc_le_gal_cyclotomic_of_remainingBadPlaces hU xl⟩ a b h, smul_zero]

variable (hLw : LocalLiftingRing.Laws PadicHodge.D) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
include hLw hP hl

lemma NP : (N : Zb) ∉ P := not_mem_nat hP t.b.lp hl t.b.sw.lN
lemma tK : LocalLiftingRing.At l K P := ⟨t.fK, hP, hl⟩
lemma localCondition_at_prime_belowTower : LocalLiftingRing.At l L P := ⟨inferInstance, hP, hl⟩

lemma box0 : TameTaylorWilesSystems.Box n (N - 2) K P (Fl.R c 0) := by
  have a := t.b.atl hP hl
  have b := t.b
  have fd := t.fd
  have lk := t.lk
  exact box_sc Fl (τ := 0) (τ₁ := 0) hLw (b.fd fd lk) (b.k0 fd lk) (b.ck fd lk) (zero_mem _) b.m0 b.hc b.hz hP hl (t.NP hLw hP hl) a.1
    (b.neg_c a.1) (b.r0 fd lk) (Fl.rep K c₁ _ (b.fd fd lk) (b.k0 fd lk) (mem_c (b.ck fd lk) b.hc) (zero_mem _) b.c₁ne (by
      show (algebraMap Zb Qb 0) ^ N ≠ _
      rw [map_zero, zero_pow b.N0.ne']
      exact b.c₁ne.symm))

lemma dη : PadicHodge.D.dR n l K P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (eta l n) := by
  have b := t.b
  have r0 : IsRep (Gal L) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep L c 0 inferInstance b.sw.k0 ((inf_le_left : kp L ≤ L) b.sw.const_mem_plusField) (zero_mem _) b.sw.c0
      (by rw [zero_pow b.N0.ne']; exact b.sw.c0.symm)) (WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ b.sw.ψrl))
  exact (hLw.res n l L K P _ _ (t.localCondition_at_prime_belowTower hLw hP hl) (t.tK hLw hP hl) (inf_le_inf_left _ (Gal_anti t.baseField_le_towerField)) (r0.mono loc_le)
    ((b.rW t.fd t.lk).mono loc_le) ⟨1, fun g _ => by simp⟩).2 _ (b.sw.wtW P hP hl)

lemma crisψ (hS : PolarisedDeformation.K.Sim) : PadicHodge.D.cris 1 l K P (c1 fun g => (ψl g)⁻¹) := by
  have b := t.b
  have i1 : IsRep (loc K P) (c1 ψl) := hu.isRep_mono loc_le (b.sw.ψrl.mono (Gal_anti t.baseField_le_towerField))
  have c := (hLw.res 1 l L K P (c1 ψl) (c1 ψl) (t.localCondition_at_prime_belowTower hLw hP hl) (t.tK hLw hP hl) (inf_le_inf_left _ (Gal_anti t.baseField_le_towerField))
    (b.sw.ψrl.mono loc_le) i1 ⟨1, fun g _ => by simp⟩).1 (b.sw.ψl1 P hP hl)
  exact cris_inv hS (t.tK hLw hP hl) i1 (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv₃ t.fd t.lk))) c

lemma crystalline_and_deRham_twisted_fermatFibre (hS : PolarisedDeformation.K.Sim) : PadicHodge.D.cris n l K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) ∧
    PadicHodge.D.dR n l K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) (eta l n) := by
  have b := t.b
  have fd := t.fd
  have lk := t.lk
  have t' := t.tK hLw hP hl
  have iw := (b.rW fd lk).mono (loc_le (P := P))
  have h := hLw.res n l K K P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) t' t' le_rfl iw
    ((b.rR fd lk).mono loc_le) ⟨1, fun g hg => by
      have e := CharacterTwistImage.tw_congr (H := loc K P) (Fl.R c 0) (a := chi ψl η') (b := fun g => (ψl g)⁻¹) (fun g hg => by
        simp [chi, t.omD hP (.inr hl) (g := g) ⟨hg.1, Gal_anti lk hg.2⟩]) g hg
      simp [gen, e]⟩
  exact ⟨h.1 (cris_tw hS t' ((b.r0 fd lk).mono loc_le) (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv₃ fd lk)))
    (t.box0 hLw hP hl).1 (t.crisψ hLw hP hl hS)), h.2 _ (t.dη hLw hP hl)⟩

end Top
end ClearedFamilyPolarisation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

lemma coe_mul' {q : ℕ} [Fact q.Prime] (x y : (Ol q)ˣ) :
    (((x * y : (Ol q)ˣ) : Ol q) : Ql q) = ((x : Ol q) : Ql q) * ((y : Ol q) : Ql q) := by
  rw [Units.val_mul]
  exact map_mul (algebraMap (Ol q) (Ql q)) _ _
lemma coe_inv' {q : ℕ} [Fact q.Prime] (x : (Ol q)ˣ) : (((x⁻¹ : (Ol q)ˣ) : Ol q) : Ql q) * ((x : Ol q) : Ql q) = 1 := by
  rw [← coe_mul', inv_mul_cancel]
  exact map_one (algebraMap (Ol q) (Ql q))

namespace Top
variable {K : Fld} (t : Top ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B K)
include t

lemma char_mul_conj_eq_cyclotomic_pow {s : G} (hs : s ∈ Gal (kp K)) (sn : s ∉ Gal K) {g : G} (hg : g ∈ Gal K) :
    ((chi ψl η' g : Ol l) : Ql l) * ((chi ψl η' (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1) := by
  have b := t.b
  obtain ⟨o1, o2⟩ := b.out_L t.fd t.lk hs sn
  have H := b.sw.ψcd s o1 o2 g (Gal_anti t.baseField_le_towerField hg)
  have cd := (b.isConjDualFiniteOrderChar_teichmuller_belowTower t.fd t.lk).cd s hs sn g hg
  have e : chi ψl η' g * chi ψl η' (s * g * s⁻¹) = (ψl g * ψl (s * g * s⁻¹))⁻¹ := by
    simp only [chi]
    rw [mul_mul_mul_comm, mul_comm (CharacterTwistImage.teichmullerUnitLift l (η' g)), cd, mul_one, mul_inv]
  rw [← coe_mul', e]
  have h := coe_inv' (ψl g * ψl (s * g * s⁻¹))
  rw [coe_mul'  (ψl g)] at h
  generalize ((((ψl g * ψl (s * g * s⁻¹))⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = y at h ⊢
  generalize ((ψl g : Ol l) : Ql l) * ((ψl (s * g * s⁻¹) : Ol l) : Ql l) = a at h H
  linear_combination (-y) * H + (eps l g ^ (N - n - 1)) * h

theorem known [NumberField K] (hSeed : T.FermatFibreInducedAutomorphy) (hBig : T.InducedRepIrreducibleAdequate) (hTy : PolarisedDeformation.K.TypeIrreducibleModEll) (hLw : LocalLiftingRing.Laws PadicHodge.D) (hS : PolarisedDeformation.K.Sim)
    (big : 2 * n + 1 < l) :
    ∃ π' : Cusp K (Fin n), Known K ιl π' (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) D ∧ Big K (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) ∧
      (∀ P ∈ D, DivAt True K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) ∧
      (∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) N) ∧ ∀ P ∈ D, ∃ X, IsPotentiallyPrincipalSeries π' P X := by
  have b := t.b
  have fd := t.fd
  have lk := t.lk
  have sw := b.sw
  have tyD : ∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) N := fun P hP =>
    CharacterTwistImage.galoisType_twist_of_split_extension t.baseField_le_towerField (t.decomposition_le_gal hP) (fun g hg => t.twistChar_eq_one_on_inertia hP hg) (sw.tyW P hP)
  have rχ : IsRep (Gal K) (c1 (chi ψl η')) := hf.rep_of (b.isCharacter_chi_belowTower fd lk)
  have rR := b.rR fd lk
  obtain ⟨π', w0, att, sph, sc, pot⟩ := hSeed N n u l jl ιl Jl Fl K c (chi ψl η') D sw.par sw.prime sw.lN fd (b.k0 fd lk)
    (b.const_mem_plusField fd lk) sw.c0 t.dvK t.two tyD rχ (fun s hs sn g hg => t.char_mul_conj_eq_cyclotomic_pow hs sn hg)
    (fun P hP hl => ⟨t.decl hP hl, t.crystalline_and_deRham_twisted_fermatFibre hLw hP hl hS⟩) (fun P hP nD nl => t.uR hP nD nl)
  obtain ⟨P₀, h0, -⟩ := id t.two
  have bg := hBig N n u l jl ιl Jl Fl K c (chi ψl η') D sw.par sw.prime sw.l1N big fd (b.k0 fd lk) (b.const_mem_plusField fd lk) sw.c0
    t.dvK ⟨P₀, h0⟩ tyD rχ fun P hP hl => t.decl hP hl
  refine ⟨π', ⟨sw.par.np.odd_of_ne_two sw.par.n2, sw.par.np.one_lt, fd, w0, att, t.dvK,
    fun P hP hl => (t.kO P hP hl).1, sph, sc, bg.1, b.polarised_twisted_fermatFibre fd lk, fun P hP nD nl => t.uR hP nD nl⟩, bg, fun P hP => ?_, tyD, pot⟩
  obtain ⟨pe, J, el, mx, nl, ϑ, tm, cp, od, inT⟩ := tyD P hP
  have lN : ¬ l ∣ N := sw.lN
  obtain ⟨-, k', Sh, -, qk, tors⟩ := (hTy l n N K ιl _ P ϑ t.fK mx (rR.mono loc_le) tm cp od inT).2 lN
  have hq : GaloisComparison.qq K P = GaloisComparison.qq L P := mh1.residueCard_eq_of_split₂ t.baseField_le_towerField mx (t.decomposition_le_gal hP)
  refine ⟨k', Sh, fun _ => ?_, N, lN, fun g hg => ?_⟩
  · rw [qk, hq]
    exact sw.lD P hP
  · have := tors g ⟨hg.1, Gal_anti Sh.1 hg.2⟩
    exact ⟨this, this⟩

lemma dvU : IsSplitPlaceSetAwayFromEll l K (RemainingBadPlaces l D B) := by
  refine ⟨fun P h => h.1, fun P h => (t.kU P h).1, fun P h => h.2.2.2, ⟨B, fun P h => h.2.1⟩, fun P h g hg => ?_⟩
  refine ⟨LocalLiftingRing.smul_max g h.1, fun o => h.2.1 fun p hp pp z => o p hp pp (mh1.nat_mem_smul.2 z), fun z => h.2.2.1 ?_,
    fun z => h.2.2.2 (mh1.nat_mem_smul.1 z)⟩
  have := t.dvK.inv _ z g⁻¹ (inv_mem hg)
  rwa [inv_smul_smul] at this

theorem exists_badPlaceData (hJU : T.UnipotentJordanForm) (hFl : PolarisedDeformation.K.Fl) (nl : n < l)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) K P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :
    ∃ Y : TameTypeData l n, Y.Ok K D (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) ∧ Y.U K = RemainingBadPlaces l D B ∧
      (∀ P : Ideal Zb, P.IsMaximal → Y.S K true P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) ∧
      ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (Y.τ P)).val := by
  have lp : l.Prime := Fact.out
  have dU := t.dvU
  obtain ⟨T, rT, tT, cT⟩ := mh1.reps_of hFl t.fd.1.tr.1 (S := RemainingBadPlaces l D B) (B := B) fun P h => ⟨h.1, h.2.1⟩
  have place : ∀ P, ∃ (s : ℕ) (nf : Fin s → ℕ) (τ' : G) (cc : Fin s → Ql l), P ∈ RemainingBadPlaces l D B → TameTaylorWilesSystems.GeneratesProLInertia l K P τ' ∧
      ∑ j, nf j = n ∧ (∀ j, 0 < nf j) ∧ Function.Injective cc ∧ (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ K P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) τ').val ∧
      TameTaylorWilesSystems.Exact nf (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) τ').val := fun P => by
    by_cases h : P ∈ RemainingBadPlaces l D B
    · obtain ⟨τ', hτ⟩ := TameTaylorWilesSystems.TameRingComponents.exists_inertia_generator (l := l) (k := K) (P := P) ⟨t.fK, h.1, h.2.2.2⟩
      obtain ⟨s, nf, pos, sum, ty, ex⟩ := hJU l n _ ((t.kU P h).2.2.2 τ' hτ.1).1
      have hs : s ≤ l := by
        have : ∑ _j : Fin s, 1 ≤ ∑ j, nf j := Finset.sum_le_sum fun j _ => pos j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
        omega
      obtain ⟨cc, ci, cr⟩ := mt1.roots (l := l) s hs
      have hq := th3.q_mod t.fK h.1 h.2.2.2 (t.localGroup_le_cyclotomic h)
      have h1 : TameTaylorWilesSystems.residueFieldCard₃ K P % l = 1 := by
        have : TameTaylorWilesSystems.residueFieldCard₃ K P % l = 1 % l := hq
        rwa [Nat.mod_eq_of_lt lp.one_lt] at this
      refine ⟨s, nf, τ', cc, fun _ => ⟨hτ, sum, pos, ci, fun j => ⟨?_, (cr j).2⟩, ty, ex⟩⟩
      rw [pow_eq_pow_mod _ (cr j).1, h1, pow_one]
    · exact ⟨0, 0, 1, 0, fun z => (h z).elim⟩
  choose s nf τ' cc hY using place
  have hU : (⟨T, s, nf, τ', cc⟩ : TameTypeData l n).U K = RemainingBadPlaces l D B := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out h
      exact dU.inv Q (tT Q hQ) g hg
    · exact cT P
  refine ⟨⟨T, s, nf, τ', cc⟩, ⟨rT, hU.symm ▸ dU, hU.symm ▸ ?_, fun P hP => t.localGroup_le_cyclotomic (tT P hP), fun P hP => (t.kU P (tT P hP)).2.2.1,
    fun P hP => (hY P (tT P hP)).2.1, fun P hP => (hY P (tT P hP)).2.2.1, fun P hP => (hY P (tT P hP)).1,
    fun P hP => (hY P (tT P hP)).2.2.2.1, fun P hP => (hY P (tT P hP)).2.2.2.2.1⟩, hU,
    fun P hP => ⟨box P hP, fun h => ?_⟩, fun P hP => (hY P (tT P hP)).2.2.2.2.2.2⟩
  · exact Set.disjoint_left.2 fun P h z => z.2.2.1 h
  · exact (hY P (tT P h)).2.2.2.2.2.1

lemma iso_red_twisted_dworkFibre_fermatFibre : Iso (Gal K) (red (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have h := iso_mono (Gal_anti t.lk) t.b.rs.isoL
  have h2 := iso_symm (CharacterTwistImage.iso_tw (fun g => CharacterTwistImage.residueUnit₃ l (ψl g)⁻¹) h)
  rw [CharacterTwistImage.red_tw, CharacterTwistImage.red_tw]
  rw [CharacterTwistImage.tw_tw] at h2
  convert h2 using 2
  funext g
  simp only [chi, map_mul, CharacterTwistImage.residueUnit_teichmullerUnitLift]
  exact mul_comm _ _

def L2h (a C : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π' : Cusp K (Fin a)) (R' : Rep a (Ol l)) (D : Set (Ideal Zb)) (Y : TameTypeData l a), Known K ι π' R' D → Two D ∅ → Lrg C l K →
  Y.Ok K D (red R') → Big K (red R') → (∀ P ∈ D, DivAt True K P R' R') →
  ∀ (b : Bool) R, Tgt K R R' (D ∪ Y.U K) → (∀ P : Ideal Zb, P.IsMaximal → Y.S K b P R) →
    (b → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val) → ∃ π, Out ι π' π R D (Y.U K) ∅ ∧ Y.Lev ι b π

theorem lift [NumberField K] (hJU : T.UnipotentJordanForm) (hSeed : T.FermatFibreInducedAutomorphy) (hBig : T.InducedRepIrreducibleAdequate) (hTy : PolarisedDeformation.K.TypeIrreducibleModEll) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hS : PolarisedDeformation.K.Sim) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) {C₂ : ℕ} (h2 : L2h n C₂) (hC : C₂ < l) (big : 2 * n + 1 < l)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) K P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :
    ∃ π π' : Cusp K (Fin n), W0 π ∧ IsAttachedIntegerExponent π ιl (hf n) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) ∧ W0 π' ∧
      IsAttachedIntegerExponent π' ιl (hf n) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) ∧ (∀ P ∈ D, IsSupercuspidalAt₂ π' P) ∧
      (∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) N) ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ RemainingBadPlaces l D B → Sph π P) ∧ (∀ P ∈ D, IsUnramifiedTwistAt π π' P) ∧
      (∀ P ∈ RemainingBadPlaces l D B, HasIwahoriFixedVector π P) ∧ (∀ P ∈ D, ∃ X, IsPotentiallyPrincipalSeries π' P X) ∧ (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P) ∧
      Irr (Gal K ⊓ Gal (cyc l)) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have b := t.b
  have fd := t.fd
  have lk := t.lk
  have n0 := b.sw.par.np.pos
  obtain ⟨π', kn, bg, dv, ty, pot⟩ := t.known hSeed hBig hTy hLw hS big
  obtain ⟨Y, ok, eU, hSY, ex⟩ := t.exists_badPlaceData hJU hFl (by omega) box
  have tgt : Tgt K (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) (D ∪ Y.U K) := by
    refine ⟨b.rVl fd lk, b.polarised_twist_at_l fd lk, t.iso_red_twisted_dworkFibre_fermatFibre, fun P hP h hl => ?_⟩
    rw [eU] at h
    have o : Off B P := by
      by_contra o
      exact h (.inr ⟨hP, o, fun z => h (.inl z), hl⟩)
    exact fun g hg => b.uVl hP o g ⟨hg.1, Gal_anti lk hg.2⟩
  obtain ⟨π, ⟨w0, att, sph, ut⟩, lev⟩ := h2 l K ιl π' _ D Y kn t.two ⟨hC, fun P hP hl => t.decl hP hl⟩ ok bg dv true _ tgt hSY
    (fun _ => ex)
  rw [eU] at sph
  refine ⟨π, π', w0, att, kn.w0, kn.att, kn.sc, ty, sph, fun P hP => ut P hP (Set.notMem_empty _), fun P hP => ?_,
    pot, kn.sph, kn.irr⟩
  have hO : ¬ GreenbergWilesCohomology.Out (kp K) Y.T P := by
    have : P ∈ Y.U K := eU ▸ hP
    exact this
  obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out hO
  have pf : HasParahoricFixedVector π Q (Y.n Q) := lev Q hQ
  have iw := (hLo n K π Q n0 fd w0.1.1).2.2.2.2.2.1 _ _ pf
  exact ((hLo n K π Q n0 fd w0.1.1).2.2.2.2.2.2.2.2.2.2 g hg w0.1).2.2.2.1 iw

end Top
end ClearedFamilyPolarisation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

lemma frob_gen {k k' : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] (le : k ≤ k') {Q : Type} [Group Q] {R : G → Q}
    (hR : IsHom (Gal k) R) {P : Ideal Zb} [P.IsMaximal] {f : ℕ} (hq : GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f)
    (u : ∀ g ∈ Ine P ⊓ Gal k, R g = 1) {φ ψ : G} (hφ : IsFrob k' P φ) (hψ : IsFrob k P ψ) : R φ⁻¹ = R ψ⁻¹ ^ f := by
  have h1 := WeilDeligneTheory.frob_dec hψ (WeilDeligneTheory.weilGroup_le_of_le le (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ))
  rw [WeilDeligneTheory.deg_sub le hq (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, mul_one, zpow_natCast] at h1
  have := hR _ (pow_mem hψ.1 f) _ (WeilDeligneTheory.mem_gal_of_mem_localInertiaGroup h1)
  rw [mul_inv_cancel_left, u _ h1, mul_one, hR.pow hψ.1] at this
  rw [hR.inv (Gal_anti le hφ.1), hR.inv hψ.1, this, inv_pow]

variable {n : ℕ}

def cu {q : ℕ} [Fact q.Prime] (ι : Ql q ≃+* ℂ) : (Ol q)ˣ →* ℂˣ :=
  Units.map (ι.toRingHom.comp (algebraMap (Ol q) (Ql q))).toMonoidHom
lemma coe_complexUnit_eq {q : ℕ} [Fact q.Prime] (ι : Ql q ≃+* ℂ) (x : (Ol q)ˣ) : ((cu ι x : ℂˣ) : ℂ) = ι ((x : Ol q) : Ql q) := rfl

end ClearedFamilyPolarisation

namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

lemma irr_iso {F : Type} [Field F] {m : ℕ} {H : Subgroup G} {r r' : Rep m F} (iso : Iso H r r') (i : Irr H r) : Irr H r' := by
  obtain ⟨X, hX⟩ := iso
  intro V hV
  have e1 : ∀ w : Fin m → F, X.val *ᵥ (X⁻¹.val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]
    simp
  rcases i (V.comap (Matrix.mulVecLin X.val)) (fun h hh v hv => by
    have hv' : X.val *ᵥ v ∈ V := hv
    have := hV h hh _ hv'
    rw [hX h hh] at this
    show X.val *ᵥ ((r h).val *ᵥ v) ∈ V
    have e2 : (X * r h * X⁻¹).val *ᵥ (X.val *ᵥ v) = X.val *ᵥ ((r h).val *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      simp
    exact e2 ▸ this) with e | e
  · left
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have : X⁻¹.val *ᵥ w ∈ V.comap (Matrix.mulVecLin X.val) := by
      show X.val *ᵥ (X⁻¹.val *ᵥ w) ∈ V
      rw [e1]; exact hw
    rw [e] at this
    have z := (Submodule.mem_bot _).1 this
    rw [← e1 w, z, Matrix.mulVec_zero]
  · right
    refine (Submodule.eq_top_iff').2 fun w => ?_
    have : X⁻¹.val *ᵥ w ∈ V.comap (Matrix.mulVecLin X.val) := e ▸ Submodule.mem_top
    have h2 : X.val *ᵥ (X⁻¹.val *ᵥ w) ∈ V := this
    rwa [e1] at h2

lemma conj_mem_gal_cyclotomic {N : ℕ} (g h : G) (hh : h ∈ Gal (cyc N)) : g * h * g⁻¹ ∈ Gal (cyc N) := by
  refine mem_Gal_cyc.2 fun z hz => ?_
  have hy : (g⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  show g (h (g⁻¹ z)) = z
  rw [mem_Gal_cyc.1 hh _ hy]
  show (g * g⁻¹) z = z
  simp

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

end ClearedFamilyPolarisation
end DworkFamily
end
end
