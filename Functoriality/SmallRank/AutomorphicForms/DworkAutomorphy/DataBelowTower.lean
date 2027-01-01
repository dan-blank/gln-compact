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

variable {k : Fld} (fk : Fd k) (lk : Lp ⊔ L ≤ k)
include fk lk
lemma fd : FiniteDimensional ℚ k := fk.1.fd
lemma k0 : K0 N n u ≤ k := b.sw.k0.trans (le_sup_right.trans lk)
lemma const_mem_plusField : c ∈ kp k := mh1.maximalReal_mono (le_sup_right.trans lk) b.sw.const_mem_plusField
lemma ck : c ∈ k := (inf_le_left : kp k ≤ k) (b.const_mem_plusField fk lk)
lemma z0 : (0 : Qb) ^ N ≠ c := by
  rw [zero_pow b.N0.ne']
  exact b.sw.c0.symm

lemma r0 : IsRep (Gal k) (Fl.R c 0) :=
  Fl.rep k c 0 (b.fd fk lk) (b.k0 fk lk) (b.ck fk lk) (zero_mem _) b.sw.c0 (b.z0 fk lk)
lemma isCharacter_inv₃ : TensorProductLifting.IsCh (Gal k) fun g => (ψl g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk))))
lemma isConjDualFiniteOrderChar_teichmuller_belowTower : IsConjDualFiniteOrderChar k fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) := CharacterTwistImage.isConjDualFiniteOrderChar_mono b.fL fk lk (CharacterTwistImage.cd_teichmullerUnitLift b.rs.cdL)
lemma chη : TensorProductLifting.IsCh (Gal k) fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) :=
  CharacterTwistImage.isCh_of_isHom_of_sm (b.isConjDualFiniteOrderChar_teichmuller_belowTower fk lk).hom (b.isConjDualFiniteOrderChar_teichmuller_belowTower fk lk).sm
lemma isCharacter_chi_belowTower : TensorProductLifting.IsCh (Gal k) (chi ψl η') := WeilDeligneTheory.A.isWeilCharacter_mul (b.isCharacter_inv₃ fk lk) (b.chη fk lk)

lemma rW : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_inv₃ fk lk)
lemma rR : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_chi_belowTower fk lk)
end B0
end ClearedFamilyPolarisation

open AutomorphicRepresentationsGL (Cusp)
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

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
lemma fK : FiniteDimensional ℚ K := t.fd.1.fd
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

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

namespace Top
variable {K : Fld} (t : Top ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B K)
include t

variable (hLw : LocalLiftingRing.Laws PadicHodge.D) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
include hLw hP hl

lemma tK : LocalLiftingRing.At l K P := ⟨t.fK, hP, hl⟩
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
