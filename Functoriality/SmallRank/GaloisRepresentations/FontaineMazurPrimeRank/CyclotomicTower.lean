import Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Main
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TowerBaseChange
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.LiftingStatement
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.DataBelowTower
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
import Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F.CyclotomicInductionSwitch
open PolarisedDeformation DworkFamily DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

section gen
variable {N n u : ℕ}

lemma ex_om' (hN : 1 < N) (g : G) : ∃ a : ZMod N, ActsOnRootsOfUnityByPow N g a := by
  obtain ⟨ζ, hζ⟩ := RootOfUnityExponent.ex_prim hN
  have N0 : NeZero N := ⟨by omega⟩
  have h1 : (g ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨(i : ZMod N), fun z hz => ?_⟩
  obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [ZMod.val_natCast_of_lt hi, map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]

lemma comm_cyc' (hN : 1 < N) {s g : G} : s * g * s⁻¹ * g⁻¹ ∈ Gal (cyc N) := by
  obtain ⟨a, ha⟩ := ex_om' hN s
  obtain ⟨b, hb⟩ := ex_om' hN g
  have e : ∀ z : Qb, z ^ N = 1 → (s * g) z = (g * s) z := fun z hz => by
    show s (g z) = g (s z)
    rw [hb z hz, map_pow, ha z hz, map_pow, hb z hz, ← pow_mul, ← pow_mul, mul_comm]
  refine mem_Gal_cyc.2 fun z hz => ?_
  have hy : ((g * s)⁻¹ z) ^ N = 1 := by
    rw [← map_pow, hz, map_one]
  have := e _ hy
  have e2 : s * g * s⁻¹ * g⁻¹ = (s * g) * (g * s)⁻¹ := by group
  rw [e2]
  show (s * g) ((g * s)⁻¹ z) = z
  rw [this]
  show (g * s) ((g * s)⁻¹ z) = z
  simp

lemma qq_modEq_one_of_isFrob (hN : 1 < N) {M : Fld} [FiniteDimensional ℚ M] {P : Ideal Zb} [P.IsMaximal] (NP : (N : Zb) ∉ P)
    (le : Gal M ≤ Gal (cyc N)) {φ : G} (hφ : IsFrob M P φ) : GaloisComparison.qq M P ≡ 1 [MOD N] := by
  obtain ⟨ζ, hζ⟩ := RootOfUnityExponent.ex_prim hN
  have h1 : φ ζ = ζ := mem_Gal_cyc.1 (le hφ.1) ζ hζ.pow_eq_one
  have h2 := FrobeniusMonomialShape.frob_root NP hφ hζ.pow_eq_one
  rw [h1] at h2
  have q1 : 1 ≤ GaloisComparison.qq M P := (WeilDeligneTheory.one_lt_residueCard₁₃ M P).le
  have z0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have e : ζ ^ (GaloisComparison.qq M P - 1) = 1 := by
    apply mul_right_cancel₀ z0
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel q1]
    exact h2.symm
  exact ((Nat.modEq_iff_dvd' q1).2 ((hζ.pow_eq_one_iff_dvd _).1 e)).symm

lemma om_pow_of_one_lt (hN : 1 < N) {g : G} {a : ZMod N} (hg : ActsOnRootsOfUnityByPow N g a) (k : ℕ) : ActsOnRootsOfUnityByPow N (g ^ k) (a ^ k) := by
  induction k with
  | zero => simpa using RootOfUnityExponent.actsByPow_one_of_mem_gal_cyclotomic hN (one_mem _)
  | succ k ih => rw [pow_succ, pow_succ]; exact CyclotomicCyclicStep.actsOnRootsOfUnityByPow_mul₂ (by omega) ih hg

end gen

end DworkFamily.F.CyclotomicInductionSwitch
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F.CyclotomicInductionSwitch
open PolarisedDeformation DworkFamily DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false


variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

structure B1 (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ)
    (L : Fld) [NumberField L] (c : Qb) (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ)
    (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (D₀ : Set (Ideal Zb)) (e m : ℕ)
    (c₁ τ₁ : Zb) (B : Finset ℕ) : Prop where
  sw : PrimeSwitchHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e
  rs : ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η'
  bo : BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η'
  m0 : 0 < m
  ml : ¬ l ∣ m
  hc : (c₁ : Qb) = c * (m : Qb) ^ N
  hτ : (τ₁ : Qb) = τ * m
  lB : l ∈ B
  pB : p ∈ B
  PrimeDivisorsMem₂ : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ B
  off : ∀ P : Ideal Zb, P.IsMaximal → Off B P → c₁ ∉ P ∧ τ₁ ^ N - c₁ ∉ P ∧ Unram L P (c1 ψp) ∧ Unram L P (c1 ψl) ∧
    (∀ φ, IsFrob L P φ → ιp ((ψp φ⁻¹ : Ol p) : Ql p) = ιl ((ψl φ⁻¹ : Ol l) : Ql l)) ∧
    ∀ g ∈ Ine P ⊓ Gal (Lp ⊔ L), CharacterTwistImage.teichmullerUnitLift l (η' g) = 1
  off2 : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram L P r ∧ ∀ g ∈ Ine P ⊓ Gal (Lp ⊔ L), CharacterTwistImage.teichmullerUnitLift p (η g) = 1

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B)
include b

lemma fL : Fd (Lp ⊔ L) := hg.fd_tr b.sw.fd b.rs.tr
lemma lp : l.Prime := Fact.out
lemma N0 : 0 < N := (by have := b.sw.par.three; omega)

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
lemma isCharacter_inv₂ : TensorProductLifting.IsCh (Gal k) fun g => (ψl g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk))))
lemma isConjDualFiniteOrderChar_teichmuller : IsConjDualFiniteOrderChar k fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) := CharacterTwistImage.isConjDualFiniteOrderChar_mono b.fL fk lk (CharacterTwistImage.cd_teichmullerUnitLift b.rs.cdL)
lemma chη : TensorProductLifting.IsCh (Gal k) fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) :=
  CharacterTwistImage.isCh_of_isHom_of_sm (b.isConjDualFiniteOrderChar_teichmuller fk lk).hom (b.isConjDualFiniteOrderChar_teichmuller fk lk).sm
lemma isCharacter_chi₂ : TensorProductLifting.IsCh (Gal k) (chi ψl η') := WeilDeligneTheory.A.isWeilCharacter_mul (b.isCharacter_inv₂ fk lk) (b.chη fk lk)

lemma rW : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_inv₂ fk lk)
lemma rR : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_chi₂ fk lk)
end B1

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B)
include b

lemma fK : FiniteDimensional ℚ (Lp ⊔ L : Fld) := b.fL.1.fd
variable (hLw : LocalLiftingRing.Laws PadicHodge.D) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
include hLw hP hl

lemma tK : LocalLiftingRing.At l (Lp ⊔ L) P := ⟨b.fK, hP, hl⟩
end B1
end DworkFamily.F.CyclotomicInductionSwitch
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F.CyclotomicInductionSwitch
open PolarisedDeformation DworkFamily DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

section seed
variable {l N n u : ℕ} [Fact l.Prime] {K : Fld} {jl : Qb →+* Ql l} {ιl : Ql l ≃+* ℂ} {Jl : Jac l jl}

theorem ram_M [NumberField K] (Fl : Fam N n u l jl Jl) {c : Qb} {χ : G → (Ol l)ˣ} (par : Par N n u) (fd : Fd K)
    (hK0 : K0 N n u ≤ K) (hcK : c ∈ K) (hc0 : c ≠ 0) (hχ : IsRep (Gal K) (c1 χ)) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) (hσ0 : σ ⟨0, par.np.pos⟩ = 1) {g : G} (hg : g ∈ Gal K)
    (e1 : TensorProductLifting.tw (Fl.R c 0) χ g = 1) : g ∈ Gal (K ⊔ cyc N) := by
  have hN := RootOfUnityExponent.one_lt par
  have fdK : FiniteDimensional ℚ K := inferInstance
  have hσK : ∀ i, σ i ∈ Gal K := fun i => (hσ i).1
  obtain ⟨θ, b, e, hb, -, hθ, hform, hind⟩ := Fl.fer K c fdK hK0 hcK hc0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have fM : Fd (K ⊔ cyc N) := RootOfUnityExponent.fd_M par hN fd hK0
  have : NumberField (K ⊔ cyc N : Fld) := hu.nf fM
  have hMK : Gal (K ⊔ cyc N) ≤ Gal K := Gal_sup_le_left
  have hϕ : IsRep (Gal (K ⊔ cyc N)) (c1 fun g => θ g * χ g) := CyclotomicCyclicStep.rep_mul hMK hθ hχ
  have hχh := hi.c1_hom hχ
  have cos := RootOfUnityExponent.cos_M par hN hK0 hσ
  obtain ⟨W₁, I1, hW₁⟩ := hi.ind_ex hσK cos hϕ
  have iso : Iso (Gal K) W₁ (TensorProductLifting.tw (Fl.R c 0) χ) := CyclotomicCyclicStep.iso_tw hχh hMK hσK hI I1 hX
  exact (CyclotomicCyclicStep.one_ind par.np.pos hσ0 I1 hg (CyclotomicCyclicStep.one_iso iso hg e1)).1

end seed
end DworkFamily.F.CyclotomicInductionSwitch
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F.CyclotomicInductionSwitch
open PolarisedDeformation DworkFamily DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

lemma big_iso {l m : ℕ} [Fact l.Prime] {K : Fld} {r r₂ : Rep m (kl l)} (i : Iso (Gal K) r r₂) (b : Big K r) : Big K r₂ := by
  refine ⟨irr_iso (iso_mono inf_le_left i) b.1, ?_, b.2.2⟩
  obtain ⟨X, hX⟩ := i
  have e : r₂ '' ((Gal K ⊓ Gal (cyc l) : Subgroup G) : Set G) =
      (fun g => X * g * X⁻¹) '' (r '' ((Gal K ⊓ Gal (cyc l) : Subgroup G) : Set G)) := by
    rw [Set.image_image]
    exact Set.image_congr fun g hg => hX g hg.1
  rw [e]
  exact TameTaylorWilesSystems.Ad.adequate_conj _ X b.2.1

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

end DworkFamily.F.CyclotomicInductionSwitch
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.CyclotomicTowerComposite
open PolarisedDeformation PolarisedDeformation.ke DworkFamily DworkFamily.SolubleExtensionTower

lemma comm_root {N : ℕ} (hN : 1 < N) (a b : G) {z : Qb} (hz : z ^ N = 1) : a (b z) = b (a z) := by
  obtain ⟨i, hi⟩ := F.CyclotomicInductionSwitch.ex_om' hN a
  obtain ⟨j, hj⟩ := F.CyclotomicInductionSwitch.ex_om' hN b
  rw [hi z hz, hj z hz, map_pow, map_pow, hi z hz, hj z hz, ← pow_mul, ← pow_mul, mul_comm]

lemma comm_cyc {N : ℕ} (hN : 1 < N) (a b : G) : (b * a)⁻¹ * (a * b) ∈ Gal (cyc N) :=
  SolubleExtensionTower.mem_Gal_cyc fun z hz => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, comm_root hN a b hz, ← AlgEquiv.mul_apply b a,
      ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl

lemma norm_cyc {N : ℕ} (hN : 1 < N) {M : Fld} (hM : M ≤ cyc N) (a : G) {g : G} (hg : g ∈ Gal M) :
    a * g * a⁻¹ ∈ Gal M := by
  have := comm_cyc hN a (g * a⁻¹)
  have e : (g * a⁻¹ * a)⁻¹ * (a * (g * a⁻¹)) = g⁻¹ * (a * g * a⁻¹) := by group
  rw [e] at this
  have h2 := mul_mem hg (Gal_anti hM this)
  simpa using h2

lemma conj_cyc {N : ℕ} (hN : 1 < N) {c c' : G} (hc : GreenbergWilesCohomology.Conj c) (hc' : GreenbergWilesCohomology.Conj c') :
    c'⁻¹ * c ∈ Gal (cyc N) :=
  SolubleExtensionTower.mem_Gal_cyc fun z hz => by
    rw [AlgEquiv.mul_apply, SolubleExtensionTower.conj_root hc (by omega) hz, ← SolubleExtensionTower.conj_root hc' (by omega) hz,
      ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl

section
variable {L M : Fld} {N : ℕ}

lemma agree (hL : Fd L) (hN : 1 < N) (hM : M ≤ cyc N) {c c' : G} (hc : GreenbergWilesCohomology.Conj c) (hc' : GreenbergWilesCohomology.Conj c')
    {x : Qb} (hx : x ∈ L ⊔ M) : c x = c' x := by
  have n' : c'⁻¹ ∉ Gal L := fun h => hL.1.cx c' hc' (by simpa using inv_mem h)
  have t : c'⁻¹ * c ∈ Gal (L ⊔ M) := mem_Gal_sup.2
    ⟨hL.1.two _ (inv_mem (hu.conj_mem hc')) _ (hu.conj_mem hc) n' (hL.1.cx c hc),
      Gal_anti hM (conj_cyc hN hc hc')⟩
  have := CharactersWithLocalConditions.mem_Gal.1 t x hx
  rw [AlgEquiv.mul_apply] at this
  have h2 : c' (c'⁻¹ (c x)) = c x := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl
  rw [← h2, this]

lemma stable (hL : Fd L) (hN : 1 < N) (hM : M ≤ cyc N) (fE : FiniteDimensional ℚ (L ⊔ M : Fld))
    {c : G} (hc : GreenbergWilesCohomology.Conj c) {x : Qb} (hx : x ∈ L ⊔ M) : c x ∈ L ⊔ M := by
  refine mem_of_fixed fun g hg => ?_
  obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
  have hs : c⁻¹ ∈ Gal (kp L) := inv_mem (hu.conj_mem hc)
  have ns : c⁻¹ ∉ Gal L := fun h => hL.1.cx c hc (by simpa using inv_mem h)
  have gk := Gal_anti hL.1.le g1
  have h1 : c⁻¹ * g * c⁻¹⁻¹ ∈ Gal L := hL.1.two _ (mul_mem hs gk) _ (inv_mem hs)
    (fun h => ns (by simpa using mul_mem h (inv_mem g1)))
    (fun h => ns (by simpa using inv_mem h))
  have h2 := norm_cyc hN hM c⁻¹ g2
  have h3 := CharactersWithLocalConditions.mem_Gal.1 (mem_Gal_sup.2 ⟨h1, h2⟩) x hx
  have h4 : c⁻¹ (g (c x)) = x := by simpa [AlgEquiv.mul_apply] using h3
  have h5 := congrArg c h4
  simpa [← AlgEquiv.mul_apply] using h5

lemma apply_eq_self_or_conj (hL : Fd L) (hN : 1 < N) (hM : M ≤ cyc N) (fE : FiniteDimensional ℚ (L ⊔ M : Fld))
    {c : G} (hc : GreenbergWilesCohomology.Conj c) {g : G} (hg : g ∈ Gal (kp (L ⊔ M))) {x : Qb} (hx : x ∈ L ⊔ M) :
    g x = x ∨ g x = c x := by
  have cx := stable hL hN hM fE hc hx
  have s1 : x + c x ∈ kp (L ⊔ M) := hf.mem_maximalRealSubfield_iff₂.2 ⟨add_mem hx cx, fun c' hc' => by
    rw [map_add, agree hL hN hM hc' hc hx, agree hL hN hM hc' hc cx, SolubleExtensionTower.conj_sq hc, add_comm]⟩
  have s2 : x * c x ∈ kp (L ⊔ M) := hf.mem_maximalRealSubfield_iff₂.2 ⟨mul_mem hx cx, fun c' hc' => by
    rw [map_mul, agree hL hN hM hc' hc hx, agree hL hN hM hc' hc cx, SolubleExtensionTower.conj_sq hc, mul_comm]⟩
  have e1 := CharactersWithLocalConditions.mem_Gal.1 hg _ s1
  have e2 := CharactersWithLocalConditions.mem_Gal.1 hg _ s2
  rw [map_add] at e1
  rw [map_mul] at e2
  have : (g x - x) * (g x - c x) = 0 := by
    linear_combination (g x) * e1 - e2
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

lemma acts_conj (hL : Fd L) (hN : 1 < N) (hM : M ≤ cyc N) (fE : FiniteDimensional ℚ (L ⊔ M : Fld))
    {c : G} (hc : GreenbergWilesCohomology.Conj c) {g : G} (hg : g ∈ Gal (kp (L ⊔ M))) (gn : g ∉ Gal (L ⊔ M)) {x : Qb}
    (hx : x ∈ L ⊔ M) : g x = c x := by
  obtain ⟨y, hy, gy⟩ : ∃ y ∈ L ⊔ M, g y ≠ y := by
    by_contra h
    push Not at h
    exact gn (CharactersWithLocalConditions.mem_Gal.2 h)
  have d : ∀ {w : Qb}, w ∈ L ⊔ M → g w = w ∨ g w = c w := fun h => apply_eq_self_or_conj hL hN hM fE hc hg h
  have y1 : g y = c y := (d hy).resolve_left gy
  rcases d hx with h | h
  · rcases d (add_mem hy hx) with h' | h'
    · rw [map_add, h, add_left_inj] at h'
      exact absurd h' gy
    · rw [map_add, map_add, y1, h, add_right_inj] at h'
      exact h.trans h'
  · exact h

theorem fd_sup_of_le_cyclotomic (hL : Fd L) (hN : 1 < N) (hM : M ≤ cyc N)
    (hs : ∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∈ P → Spl L P) : Fd (L ⊔ M) := by
  have f1 := fd_cyc (by omega : 0 < N)
  have fL := hL.1.fd
  have fM : FiniteDimensional ℚ M := FiniteDimensional.of_injective
    (IntermediateField.inclusion hM).toLinearMap (IntermediateField.inclusion_injective hM)
  have fE : FiniteDimensional ℚ (L ⊔ M : Fld) := inferInstance
  obtain ⟨c, hc⟩ := hu.conj_ex
  have cxE : ∀ c', GreenbergWilesCohomology.Conj c' → c' ∉ Gal (L ⊔ M) := fun c' hc' m =>
    hL.1.cx c' hc' (Gal_anti le_sup_left m)
  have two : ∀ g ∈ Gal (kp (L ⊔ M)), ∀ h ∈ Gal (kp (L ⊔ M)), g ∉ Gal (L ⊔ M) → h ∉ Gal (L ⊔ M) →
      g * h ∈ Gal (L ⊔ M) := fun g hg h hh gn hn => CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    rw [AlgEquiv.mul_apply, acts_conj hL hN hM fE hc hh hn hx,
      acts_conj hL hN hM fE hc hg gn (stable hL hN hM fE hc hx), SolubleExtensionTower.conj_sq hc]
  have key : ∀ g ∈ Gal (kp (L ⊔ M)), g ∈ Gal L → g ∈ Gal (L ⊔ M) := fun g hg gL => by
    by_contra gn
    have := two g hg c (hu.conj_mem hc) gn (cxE c hc)
    exact hL.1.cx c hc (by simpa using mul_mem (inv_mem gL) (Gal_anti le_sup_left this))
  have kL : Gal (kp (L ⊔ M)) ≤ Gal (kp L) := Gal_anti (hu.totally_real_subfield_mono le_sup_left)
  refine ⟨⟨hf.totallyReal_maximalRealSubfield₂ _, inf_le_left, fE, two, cxE, fun P hP g hg => ?_⟩, ?_, ?_⟩
  · refine key g hg.2 ?_
    by_cases hNP : (N : Zb) ∈ P
    · exact hs P hP hNP ⟨Ine_le_Dec P hg.1, kL hg.2⟩
    · exact hL.1.unr P hP ⟨hg.1, kL hg.2⟩
  · obtain ⟨E, a, b, d⟩ := hL.2.1
    exact ⟨E, a, b.trans le_sup_left, d⟩
  · obtain ⟨m, x, a, b, d⟩ := hL.2.2
    exact ⟨m, x, a, le_sup_left (b := M) b, d⟩

end

end DworkFamily.Q.CyclotomicTowerComposite

end
end
