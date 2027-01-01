import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.HilbertIrreducibility
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Functoriality.SmallRank.Curves.MoretBailly.TotallyRealField
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DecompositionAndGeometricGroups
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
section
open Finset
open scoped Classical
noncomputable section
namespace TotallyRealModularity.D.k
variable (G : Type) {X : Type} [Group G] [Fintype G] [MulAction G X]
def Two (X : Type) [MulAction G X] : Prop := ∀ g : G, g ≠ 1 → ∃ P P' : X, ∀ z, g • z = z ↔ z = P ∨ z = P'
def ca (P : X) : ℕ := #{g : G | g ≠ 1 ∧ g • P = P}
def cb (P : X) : ℕ := #{g : G | g ≠ 1 ∧ g • P = P ∧ ∀ z : X, g • z = z → z = P}
def OrbitFinset (P : X) : Finset X := univ.image fun g : G => g • P
def StabilizerWeightSum (A : Finset X) : ℕ := ∑ P ∈ A, (ca G P + cb G P)
def Inv (A : Finset X) : Prop := ∀ g : G, ∀ P ∈ A, g • P ∈ A
variable {G}
theorem mem_orbitFinset {P z : X} : z ∈ OrbitFinset G P ↔ ∃ g : G, g • P = z := by simp [OrbitFinset]
theorem ca_add_one_eq_card_stabilizer (P : X) : ca G P + 1 = Nat.card (MulAction.stabilizer G P) := by
  have : (univ.filter fun g : G => g • P = P) = insert 1 (univ.filter fun g : G => g ≠ 1 ∧ g • P = P) := by
    ext g; by_cases h : g = 1 <;> simp [h]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ca, ← card_insert_of_notMem (a := (1 : G)) (by simp), ← this]
  simp
theorem card_Ob_mul_ca_add_one (P : X) : #(OrbitFinset G P) * (ca G P + 1) = Fintype.card G := by
  have h : ((OrbitFinset G P : Finset X) : Set X) = MulAction.orbit G P := by
    ext z; simp [mem_orbitFinset, MulAction.mem_orbit_iff]
  rw [ca_add_one_eq_card_stabilizer, ← Set.ncard_coe_finset, h, ← MulAction.index_stabilizer, Subgroup.index_mul_card,
    Nat.card_eq_fintype_card]
theorem fix_conj (u g : G) (z : X) : (u * g * u⁻¹) • z = z ↔ g • (u⁻¹ • z) = u⁻¹ • z := by
  rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul]
theorem ca_smul_eq (u : G) (P : X) : ca G (u • P) = ca G P := by
  symm; refine card_equiv (MulAut.conj u).toEquiv fun g => ?_
  simp [fix_conj]
theorem stabilizerCount_smul (u : G) (P : X) : cb G (u • P) = cb G P := by
  symm; refine card_equiv (MulAut.conj u).toEquiv fun g => ?_
  simp only [mem_filter, mem_univ, true_and, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, fix_conj,
    inv_smul_smul, ne_eq, conj_eq_one_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · rw [← h _ hz, smul_inv_smul]
  · exact MulAction.injective u (h (u • z) (by simpa using hz))
theorem Wt_orbitFinset_add_card (P : X) : StabilizerWeightSum G (OrbitFinset G P) + #(OrbitFinset G P) = Fintype.card G + #(OrbitFinset G P) * cb G P := by
  have : StabilizerWeightSum G (OrbitFinset G P) = #(OrbitFinset G P) * (ca G P + cb G P) := by
    rw [StabilizerWeightSum, sum_congr rfl (g := fun _ => ca G P + cb G P), sum_const, smul_eq_mul]
    intro z hz; obtain ⟨g, rfl⟩ := mem_orbitFinset.1 hz; rw [ca_smul_eq, stabilizerCount_smul]
  rw [this, ← card_Ob_mul_ca_add_one P]; ring
theorem Inv.sub {A : Finset X} (h : Inv G A) {P : X} (hP : P ∈ A) : OrbitFinset G P ⊆ A := fun z hz => by
  obtain ⟨g, rfl⟩ := mem_orbitFinset.1 hz; exact h g P hP
def Gd (G : Type) [Group G] [Fintype G] [MulAction G X] (A : Finset X) : Prop := Inv G A ∧ ∀ P ∈ A, 0 < ca G P
theorem Gd.rem {A : Finset X} (h : Gd G A) {P : X} (hP : P ∈ A) :
    StabilizerWeightSum G A + #(OrbitFinset G P) = StabilizerWeightSum G (A \ OrbitFinset G P) + Fintype.card G + #(OrbitFinset G P) * cb G P := by
  have := sum_sdiff (f := fun z => ca G z + cb G z) (h.1.sub hP)
  have h2 := Wt_orbitFinset_add_card (G := G) P
  simp only [StabilizerWeightSum] at *; omega
end TotallyRealModularity.D.k
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace TotallyRealModularity.D.k
variable {G : Type} {X : Type} [Group G] [Fintype G] [MulAction G X]
theorem Inv.res {A : Finset X} (h : Inv G A) (S : Subgroup G) : Inv S A := fun g => h g.1
end TotallyRealModularity.D.k
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over cnt)
open DworkFamily.M (HasFrobeniusFixedEntries IsAdaptedBasisAtZero om rs chr FQx)
noncomputable section
namespace TotallyRealModularity.D
abbrev RankTwoDworkFamily (N l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (J : Jac l j) : Type := Fam N 2 (N - 1) l j J
abbrev RankTwoDworkParameters (N : ℕ) : Prop := Par₂ N 2 (N - 1) ∧ 7 ≤ N
variable {l N : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}
def eu (l : ℕ) [Fact l.Prime] (g : G) : (Ol l)ˣ := Units.map (EllipticTateModule.zO l).toMonoidHom (EllipticTateModule.ez l g)
def WeightZeroOneTwistedFibre (F : RankTwoDworkFamily N l j J) (a : Qb) : Rep 2 (Ol l) := TensorProductLifting.tw (F.R 1 a) fun g => eu l g ^ ((N - 3) / 2)
structure Mon (F : RankTwoDworkFamily N l j J) (q : ℕ) (Y : GL (Fin 2) (kl l)) : Prop where
  sl : ∀ s : GL (Fin 2) (kl l), HasFrobeniusFixedEntries q s → s.val.det = 1 → ∃ g, Geo g ∧ F.rhob g = Y * s * Y⁻¹
  rat : ∀ g, ScalesParameterByRootOfUnity N 2 (N - 1) g → HasFrobeniusFixedEntries q (Y⁻¹ * F.rhob g * Y)
  det : ∀ g σ, ScalesParameterByRootOfUnity N 2 (N - 1) g → Over g σ → (F.rhob g).val.det * om l σ ^ (N - 2) = 1
end TotallyRealModularity.D
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over cnt MemPowersMod ActsOnRootsOfUnityByPow GK kc tt rd gn)
open DworkFamily.M (HasFrobeniusFixedEntries IsAdaptedBasisAtZero om rs chr FQx IsDiagonalGL)
noncomputable section
namespace TotallyRealModularity.D.o
variable {k : Type} [Field k]

def sl (a b c d : k) (h : a * d - b * c = 1) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rw [Matrix.det_fin_two_of, h]; exact one_ne_zero)
def up (b : k) : GL (Fin 2) k := sl 1 b 0 1 (by simp)
variable {p f : ℕ} [Fact p.Prime] [CharP k p]
end TotallyRealModularity.D.o
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over cnt MemPowersMod ActsOnRootsOfUnityByPow GK kc tt rd gn)
open DworkFamily.M (HasFrobeniusFixedEntries IsAdaptedBasisAtZero om rs chr FQx IsDiagonalGL)
noncomputable section
namespace TotallyRealModularity.D.o
open DworkFamily.M.MonodromyDecompositionGroup (constant_mul₂ constant_one₂ constant_pow mul_ap ap_inv inv_ap pow_val PowerParameterSubfield alg)
open DworkFamily (Kb)
variable {N n u : ℕ}
lemma u_pow (P : Par₂ N n u) : (u : ZMod N) ^ n = 1 := by
  have := pow_orderOf_eq_one (u : ZMod N)
  rwa [P.ord] at this

lemma inA_one (P : Par₂ N n u) : MemPowersMod N n u 1 := ⟨0, P.np.pos, by simp⟩

lemma inA_mul (P : Par₂ N n u) {a b : ZMod N} (ha : MemPowersMod N n u a) (hb : MemPowersMod N n u b) :
    MemPowersMod N n u (a * b) := by
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  refine ⟨(i + j) % n, Nat.mod_lt _ P.np.pos, ?_⟩
  rw [← pow_add, ← P.ord, pow_mod_orderOf]

lemma inA_exists_inv (P : Par₂ N n u) {a : ZMod N} (ha : MemPowersMod N n u a) :
    ∃ b, MemPowersMod N n u b ∧ a * b = 1 := by
  obtain ⟨i, hi, rfl⟩ := ha
  refine ⟨(u : ZMod N) ^ (n - i), ⟨(n - i) % n, Nat.mod_lt _ P.np.pos, ?_⟩, ?_⟩
  · rw [← P.ord, pow_mod_orderOf]
  · rw [← pow_add, Nat.add_sub_cancel' hi.le, u_pow P]

lemma cyclotomicExponent_one (P : Par₂ N n u) : ActsOnRootsOfUnityByPow N 1 1 := fun z _ => by
  haveI : Fact (1 < N) := ⟨by have := P.three; omega⟩
  rw [ZMod.val_one, pow_one]; rfl

lemma cyclotomicExponent_mul (P : Par₂ N n u) {σ τ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (k : ActsOnRootsOfUnityByPow N τ b) :
    ActsOnRootsOfUnityByPow N (σ * τ) (a * b) := fun z hz => by
  have : 0 < N := by have := P.three; omega
  show σ (τ z) = _
  rw [k z hz, map_pow, h z hz, pow_val hz a b this]

lemma cyclotomicExponent_inv (P : Par₂ N n u) {σ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (hb : a * b = 1) :
    ActsOnRootsOfUnityByPow N σ⁻¹ b := fun z hz => by
  have h0 : 0 < N := by have := P.three; omega
  have h1 : z ^ (1 : ZMod N).val = z := (cyclotomicExponent_one P z hz).symm
  apply σ.injective
  have e : σ (σ⁻¹ z) = z := σ.apply_symm_apply z
  rw [e, map_pow, h z hz, ← pow_val hz a b h0, hb, h1]

variable (N n u) in
def G0 (P : Par₂ N n u) : Subgroup GK where
  carrier := {g | ScalesParameterByRootOfUnity N n u g}
  one_mem' := ⟨1, 1, 1, fun _ => rfl, inA_one P, cyclotomicExponent_one P, one_pow _, by rw [constant_one₂, one_mul]; rfl⟩
  mul_mem' := by
    rintro g h ⟨σ, a, z, hσ, ha, hO, hz, ht⟩ ⟨σ', a', z', hσ', ha', hO', hz', ht'⟩
    refine ⟨σ * σ', a * a', σ z' * z, fun x => ?_, inA_mul P ha ha', cyclotomicExponent_mul P hO hO', ?_, ?_⟩
    · rw [mul_ap, hσ', hσ]; rfl
    · rw [mul_pow, ← map_pow, hz', hz, map_one, one_mul]
    · rw [mul_ap, ht', map_mul, ht, hσ, constant_mul₂, mul_assoc]
  inv_mem' := by
    rintro g ⟨σ, a, z, hσ, ha, hO, hz, ht⟩
    obtain ⟨b, hb, hab⟩ := inA_exists_inv P ha
    have hz0 : z ≠ 0 := by
      rintro rfl
      have : 0 < N := by have := P.three; omega
      simp [this.ne'] at hz
    have ho : Over g⁻¹ σ⁻¹ := fun x => by
      have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
      conv_lhs => rw [← e, ← hσ]
      exact inv_ap g _
    refine ⟨σ⁻¹, b, σ⁻¹ z⁻¹, ho, hb, cyclotomicExponent_inv P hO hab, ?_, ?_⟩
    · rw [← map_pow, inv_pow, hz, inv_one, map_one]
    · have e : σ (σ⁻¹ z⁻¹) = z⁻¹ := σ.apply_symm_apply _
      apply g.injective
      rw [ap_inv, map_mul, hσ, e, ht, ← mul_assoc, ← constant_mul₂, inv_mul_cancel₀ hz0, constant_one₂, one_mul]

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

def rr (P : Par₂ N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) :
    G0 N n u P →* GL (Fin n) (kl p) :=
  MonoidHom.mk' (fun g => X⁻¹ * F.rhob g.1 * X) fun a b => by
    rw [show ((a * b : G0 N n u P) : GK) = a.1 * b.1 from rfl, F.mul _ _ a.2 b.2]
    group

def C0 (P : Par₂ N n u) : Subgroup (G0 N n u P) where
  carrier := {g | Over g.1 1}
  one_mem' _ := rfl
  mul_mem' {g h} h1 h3 x := by
    show g.1 (h.1 _) = _
    rw [h3, h1]; rfl
  inv_mem' {g} h1 x := by
    show g.1⁻¹ _ = _
    have : g.1 (kc x) = kc x := h1 x
    conv_lhs => rw [← this]
    exact inv_ap _ _

end TotallyRealModularity.D.o
end
end
