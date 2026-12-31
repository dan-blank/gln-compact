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
set_option linter.unusedSectionVars false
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
theorem self_mem_orbitFinset (P : X) : P ∈ OrbitFinset G P := mem_orbitFinset.2 ⟨1, one_smul _ _⟩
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
theorem Inv.diff {A : Finset X} (h : Inv G A) (P : X) : Inv G (A \ OrbitFinset G P) := fun g z hz => by
  rw [mem_sdiff] at hz ⊢
  refine ⟨h g z hz.1, fun h' => hz.2 ?_⟩
  obtain ⟨u, hu⟩ := mem_orbitFinset.1 h'
  exact mem_orbitFinset.2 ⟨g⁻¹ * u, by rw [mul_smul, hu, inv_smul_smul]⟩
def Gd (G : Type) [Group G] [Fintype G] [MulAction G X] (A : Finset X) : Prop := Inv G A ∧ ∀ P ∈ A, 0 < ca G P
theorem Gd.diff {A : Finset X} (h : Gd G A) (P : X) : Gd G (A \ OrbitFinset G P) :=
  ⟨h.1.diff P, fun z hz => h.2 z (mem_sdiff.1 hz).1⟩
theorem Gd.rem {A : Finset X} (h : Gd G A) {P : X} (hP : P ∈ A) :
    StabilizerWeightSum G A + #(OrbitFinset G P) = StabilizerWeightSum G (A \ OrbitFinset G P) + Fintype.card G + #(OrbitFinset G P) * cb G P := by
  have := sum_sdiff (f := fun z => ca G z + cb G z) (h.1.sub hP)
  have h2 := Wt_orbitFinset_add_card (G := G) P
  simp only [StabilizerWeightSum] at *; omega
theorem half {P : X} (h : 0 < ca G P) : 2 * #(OrbitFinset G P) ≤ Fintype.card G := by
  rw [← card_Ob_mul_ca_add_one P]; nlinarith
theorem Gd.big {A : Finset X} (h : Gd G A) : A = ∅ ∨ Fintype.card G ≤ 2 * StabilizerWeightSum G A := by
  rcases A.eq_empty_or_nonempty with h0 | ⟨P, hP⟩
  · exact Or.inl h0
  · have := h.rem hP; have := half (h.2 P hP); right; omega
theorem ca_pos_iff_exists_smul_eq {P : X} : 0 < ca G P ↔ ∃ g : G, g ≠ 1 ∧ g • P = P := by
  simp [ca, card_pos, Finset.Nonempty]
theorem total (h : Two G X) : ∃ Y : Finset X, Gd G Y ∧ (∀ P, 0 < ca G P → P ∈ Y) ∧ StabilizerWeightSum G Y + 2 = 2 * Fintype.card G := by
  choose P P' hP using fun g : {g : G // g ≠ 1} => h g.1 g.2
  obtain ⟨Y, hY⟩ : ∃ Y : Finset X, ∀ z, z ∈ Y ↔ 0 < ca G z := by
    refine ⟨univ.image P ∪ univ.image P', fun z => ?_⟩
    simp only [ca_pos_iff_exists_smul_eq, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩) <;> exact ⟨g.1, g.2, (hP g _).2 (by simp)⟩
    · rintro ⟨g, h1, h2⟩
      exact ((hP ⟨g, h1⟩ z).1 h2).imp (fun e => ⟨_, e.symm⟩) fun e => ⟨_, e.symm⟩
  refine ⟨Y, ⟨fun g z hz => (hY _).2 (by rw [ca_smul_eq]; exact (hY _).1 hz), fun z => (hY z).1⟩, fun z => (hY z).2, ?_⟩
  have e1 : StabilizerWeightSum G Y = ∑ g : G, (#{z ∈ Y | g ≠ 1 ∧ g • z = z} + #{z ∈ Y | g ≠ 1 ∧ g • z = z ∧ ∀ y : X, g • y = y → y = z}) := by
    simp only [StabilizerWeightSum, ca, cb, card_filter, ← sum_add_distrib]; exact sum_comm
  have e2 : ∀ g : G, (#{z ∈ Y | g ≠ 1 ∧ g • z = z} + #{z ∈ Y | g ≠ 1 ∧ g • z = z ∧ ∀ y : X, g • y = y → y = z}) =
      if g ≠ 1 then 2 else 0 := by
    intro g
    split_ifs with h1
    · obtain ⟨a, b, hab⟩ := h g h1
      have hy : ∀ z : X, g • z = z → z ∈ Y := fun z hz => (hY z).2 (ca_pos_iff_exists_smul_eq.2 ⟨g, h1, hz⟩)
      have f1 : {z ∈ Y | g ≠ 1 ∧ g • z = z} = {a, b} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton, ← hab]; exact ⟨fun h => h.2.2, fun h => ⟨hy z h, h1, h⟩⟩
      rw [f1]
      by_cases e : a = b
      · subst e
        have f2 : {z ∈ Y | g ≠ 1 ∧ g • z = z ∧ ∀ y : X, g • y = y → y = z} = {a} := by
          ext z; simp only [mem_filter, mem_singleton, hab, or_self]
          exact ⟨fun h => h.2.2.1, fun h => ⟨hy z ((hab z).2 (Or.inl h)), h1, h, fun y e => e.trans h.symm⟩⟩
        rw [f2]; simp
      · have f2 : {z ∈ Y | g ≠ 1 ∧ g • z = z ∧ ∀ y : X, g • y = y → y = z} = ∅ :=
          filter_eq_empty_iff.2 fun z _ h =>
            e ((h.2.2 a ((hab a).2 (Or.inl rfl))).trans (h.2.2 b ((hab b).2 (Or.inr rfl))).symm)
        rw [f2, card_pair e]; simp
    · simp [not_not.1 h1]
  rw [e1, sum_congr rfl fun g _ => e2 g, ← sum_filter, sum_const, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
  have : 0 < Fintype.card G := Fintype.card_pos
  simp only [smul_eq_mul]; omega
theorem free_dvd (A : Finset X) (h : Inv G A) (h0 : ∀ P ∈ A, ca G P = 0) : Fintype.card G ∣ #A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
    · simp
    · have h1 := ih (A \ OrbitFinset G P) (sdiff_ssubset (h.sub hP) ⟨P, self_mem_orbitFinset P⟩) (h.diff P) fun z hz => h0 z (mem_sdiff.1 hz).1
      have h2 := card_Ob_mul_ca_add_one (G := G) P
      rw [h0 P hP, zero_add, mul_one] at h2
      rw [← card_sdiff_add_card_eq_card (h.sub hP), h2]; exact dvd_add h1 dvd_rfl
theorem frob (h : Two G X) (P : X) (hP : ∀ g : G, g • P = P) (A : Finset X) (hA : Inv G A) (hn : P ∉ A) :
    #A = 0 ∨ #A = cb G P + 1 ∨ Fintype.card G ≤ #A := by
  by_cases h0 : ∀ z ∈ A, ca G z = 0
  · rcases Nat.eq_zero_or_pos #A with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Nat.le_of_dvd e (free_dvd A hA h0)))
  push Not at h0
  obtain ⟨R, hR, hR0⟩ := h0
  have hR1 := Nat.pos_of_ne_zero hR0
  have hne : R ≠ P := fun e => hn (e ▸ hR)
  obtain ⟨Y, hY, hY1, hY2⟩ := total h
  have oP : OrbitFinset G P = {P} := by ext z; simp [mem_orbitFinset, hP, eq_comm]
  have hPY : P ∈ Y := hY1 P (by obtain ⟨g, h1, _⟩ := ca_pos_iff_exists_smul_eq.1 hR1; exact ca_pos_iff_exists_smul_eq.2 ⟨g, h1, hP g⟩)
  have hb : cb G R = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ hg => hne (hg.2.2 P (hP g)).symm)
  have r1 := hY.rem hPY
  have r2 := (hY.diff P).rem (P := R) (by simp [oP, hne, hY1 R hR1])
  have r3 := half hR1
  have r4 := ((hY.diff P).diff R).big
  rw [hb] at r2
  have c1 : #(OrbitFinset G P) = 1 := by rw [oP]; rfl
  rw [c1] at r1
  rcases r4 with r4 | r4
  swap
  · omega
  have r5 : StabilizerWeightSum G ((Y \ OrbitFinset G P) \ OrbitFinset G R) = 0 := by rw [r4]; rfl
  have hd := free_dvd (A \ OrbitFinset G R) (hA.diff R) fun z hz => by
    by_contra hc
    have : z ∈ (Y \ OrbitFinset G P) \ OrbitFinset G R := by
      rw [mem_sdiff] at hz
      simp only [mem_sdiff, oP, mem_singleton]
      exact ⟨⟨hY1 z (Nat.pos_of_ne_zero hc), fun e => hn (e ▸ hz.1)⟩, hz.2⟩
    simp [r4] at this
  have := card_sdiff_add_card_eq_card (hA.sub hR)
  rcases Nat.eq_zero_or_pos #(A \ OrbitFinset G R) with e | e
  · omega
  · have := Nat.le_of_dvd e hd; omega
end TotallyRealModularity.D.k
end
end
section
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
noncomputable section
namespace TotallyRealModularity.D.k
variable {G : Type} {X : Type} [Group G] [Fintype G] [MulAction G X]
theorem Two.sub (h : Two G X) (S : Subgroup G) : Two S X := fun g hg => h g.1 fun e => hg (Subtype.ext e)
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
def Ord (N p f : ℕ) : Prop := orderOf (p : ZMod N) = f ∧ 0 < f ∧ ∀ i : ℕ, (p : ZMod N) ^ i ≠ -1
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

theorem GL2_det_entries_ne_zero (g : GL (Fin 2) k) : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by
  rw [← Matrix.det_fin_two]; exact Matrix.GeneralLinearGroup.det_ne_zero g

theorem tr_conj (a x : GL (Fin 2) k) : (a * x * a⁻¹).val.trace = x.val.trace := by
  rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

theorem det_conj (a x : GL (Fin 2) k) : (a * x * a⁻¹).val.det = x.val.det := by
  rw [Units.val_mul, Matrix.det_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

def sl (a b c d : k) (h : a * d - b * c = 1) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rw [Matrix.det_fin_two_of, h]; exact one_ne_zero)
theorem sl_val (a b c d : k) (h) : (sl a b c d h).val = !![a, b; c, d] := rfl
theorem sl_det (a b c d : k) (h) : (sl a b c d h).val.det = 1 := by rw [sl_val, Matrix.det_fin_two_of, h]
def up (b : k) : GL (Fin 2) k := sl 1 b 0 1 (by simp)
def lo (c : k) : GL (Fin 2) k := sl 1 0 c 1 (by simp)

variable (k) in
def FrobeniusFixedSubfield₃ (p f : ℕ) [Fact p.Prime] [CharP k p] : Subfield k := RingHom.eqLocusField (iterateFrobenius k p f) (RingHom.id k)
variable {p f : ℕ} [Fact p.Prime] [CharP k p]
theorem mem_frobeniusFixedSubfield₃ {x : k} : x ∈ FrobeniusFixedSubfield₃ k p f ↔ x ^ p ^ f = x := Iff.rfl
theorem sl_rat {a b c d : k} (h) (ha : a ∈ FrobeniusFixedSubfield₃ k p f) (hb : b ∈ FrobeniusFixedSubfield₃ k p f) (hc : c ∈ FrobeniusFixedSubfield₃ k p f) (hd : d ∈ FrobeniusFixedSubfield₃ k p f) :
    HasFrobeniusFixedEntries (p ^ f) (sl a b c d h) := fun i j => by
  fin_cases i <;> fin_cases j <;> simpa [sl_val, ← mem_frobeniusFixedSubfield₃]

theorem n23 (h5 : 5 ≤ p) : (2 : k) ≠ 0 ∧ (3 : k) ≠ 0 := by
  constructor
  · intro e
    have := Nat.le_of_dvd two_pos ((CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast e)); omega
  · intro e
    have := Nat.le_of_dvd three_pos ((CharP.cast_eq_zero_iff k p 3).1 (by exact_mod_cast e)); omega

theorem perf (h5 : 5 ≤ p) (S : Subgroup (GL (Fin 2) k)) (h : ∀ a b : GL (Fin 2) k, HasFrobeniusFixedEntries (p ^ f) a → a.val.det = 1 →
    HasFrobeniusFixedEntries (p ^ f) b → b.val.det = 1 → a * b * a⁻¹ * b⁻¹ ∈ S) (s : GL (Fin 2) k) (hs : HasFrobeniusFixedEntries (p ^ f) s) (ds : s.val.det = 1) :
    s ∈ S := by
  obtain ⟨n2, n3⟩ := n23 (k := k) h5
  have m2 : (2 : k) ∈ FrobeniusFixedSubfield₃ k p f := ofNat_mem _ 2
  have m3 : (3 : k) ∈ FrobeniusFixedSubfield₃ k p f := ofNat_mem _ 3
  have m0 := (FrobeniusFixedSubfield₃ k p f).zero_mem
  have m1 := (FrobeniusFixedSubfield₃ k p f).one_mem
  have U : ∀ b ∈ FrobeniusFixedSubfield₃ k p f, up b ∈ S := fun b hb => by
    have := h (sl 2 0 0 2⁻¹ (by simp [n2])) (up (b / 3)) (sl_rat _ m2 m0 m0 (inv_mem m2)) (sl_det ..)
      (sl_rat _ m1 (div_mem hb m3) m0 m1) (sl_det ..)
    convert this using 1
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up, sl_val, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; ring
  have L : ∀ b ∈ FrobeniusFixedSubfield₃ k p f, lo b ∈ S := fun b hb => by
    have := h (sl 2⁻¹ 0 0 2 (by simp [n2])) (lo (b / 3)) (sl_rat _ (inv_mem m2) m0 m0 m2) (sl_det ..)
      (sl_rat _ m1 m0 (div_mem hb m3) m1) (sl_det ..)
    convert this using 1
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lo, sl_val, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; ring
  have key : ∀ s : GL (Fin 2) k, s.val 0 0 ∈ FrobeniusFixedSubfield₃ k p f → s.val 1 0 ∈ FrobeniusFixedSubfield₃ k p f → s.val 1 1 ∈ FrobeniusFixedSubfield₃ k p f → s.val.det = 1 →
      s.val 1 0 ≠ 0 → s ∈ S := fun s a c d ds c0 => by
    have := mul_mem (mul_mem (U _ (div_mem (sub_mem a m1) c)) (L _ c)) (U _ (div_mem (sub_mem d m1) c))
    convert this using 1
    rw [Matrix.det_fin_two] at ds
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up, lo, sl_val, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · ring
    · linear_combination -ds
    · ring
  by_cases c0 : s.val 1 0 = 0
  · have D := GL2_det_entries_ne_zero s
    have v : ∀ i, (s * lo 1).val i 0 = s.val i 0 + s.val i 1 ∧ (s * lo 1).val i 1 = s.val i 1 := fun i => by
      simp [lo, sl_val, Matrix.mul_apply, Fin.sum_univ_two]
    have := key (s * lo 1) (by rw [(v 0).1]; exact add_mem (hs 0 0) (hs 0 1))
      (by rw [(v 1).1]; exact add_mem (hs 1 0) (hs 1 1)) (by rw [(v 1).2]; exact hs 1 1)
      (by rw [Units.val_mul, Matrix.det_mul, ds, lo, sl_det, one_mul])
      (by rw [(v 1).1, c0, zero_add]; intro z; simp [z, c0] at D)
    exact (S.mul_mem_cancel_right (L 1 m1)).1 this
  · exact key s (hs 0 0) (hs 1 0) (hs 1 1) ds c0

theorem four (h5 : 5 ≤ p) (A : GL (Fin 2) k) (T : AddSubgroup k) (h : ∀ s : GL (Fin 2) k, HasFrobeniusFixedEntries (p ^ f) s → s.val.det = 1 →
    s.val.trace ≠ 0 → (A * s).val.trace ∈ T) (i j : Fin 2) : A.val i j ∈ T := by
  obtain ⟨n2, n3⟩ := n23 (k := k) h5
  have m0 := (FrobeniusFixedSubfield₃ k p f).zero_mem
  have m1 := (FrobeniusFixedSubfield₃ k p f).one_mem
  have o2 : (1 + 1 : k) ≠ 0 := by rwa [one_add_one_eq_two]
  have t1 := h (up 0) (sl_rat _ m1 m0 m0 m1) (sl_det ..) (by simpa [up, sl_val] using o2)
  have t2 := h (up 1) (sl_rat _ m1 m1 m0 m1) (sl_det ..) (by simpa [up, sl_val] using o2)
  have t3 := h (lo 1) (sl_rat _ m1 m0 m1 m1) (sl_det ..) (by simpa [lo, sl_val] using o2)
  have t4 := h (sl (1 + 1) 1 1 1 (by simp)) (sl_rat _ (add_mem m1 m1) m1 m1 m1) (sl_det ..)
    (by rw [sl_val, Matrix.trace_fin_two_of]; norm_num; exact n3)
  simp only [up, lo, sl_val, Units.val_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at t1 t2 t3 t4
  simp at t1 t2 t3 t4
  have a : A.val 0 0 ∈ T := by convert add_mem (sub_mem (sub_mem t4 t2) t3) (sub_mem t1 (zero_mem T)) using 1; ring
  fin_cases i <;> fin_cases j
  · exact a
  · convert sub_mem t3 t1 using 1; simp
  · convert sub_mem t2 t1 using 1; simp
  · convert sub_mem t1 a using 1; simp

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

lemma apply_tt_pow_of_mem_G0 (P : Par₂ N n u) {g : GK} (hg : g ∈ G0 N n u P) : g (tt ^ N) = tt ^ N := by
  obtain ⟨σ, a, z, hσ, -, -, hz, ht⟩ := hg
  rw [map_pow, ht, mul_pow, ← constant_pow, hz, constant_one₂, one_mul]

lemma apply_eq_self_of_mem_Fx (P : Par₂ N n u) {g : GK} (hg : g ∈ G0 N n u P) {w : Kb} (hw : w ∈ PowerParameterSubfield N) : g w = w := by
  have : PowerParameterSubfield N ≤ RingHom.eqLocusField (g : Kb →+* Kb) (RingHom.id Kb) :=
    Subfield.closure_le.2 (by rintro _ rfl; exact apply_tt_pow_of_mem_G0 P hg)
  exact this hw

lemma orbit (P : Par₂ N n u) (y : Kb) : ∃ O : Set Kb, O.Finite ∧ ∀ g ∈ G0 N n u P, g y ∈ O := by
  have hN : 0 < N := by have := P.three; omega
  have := alg (N := N) hN
  set q := minpoly (PowerParameterSubfield N) y with hq
  have q0 : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)
  refine ⟨q.rootSet Kb, q.rootSet_finite Kb, fun g hg => ?_⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨q0, ?_⟩
  have e : (g : Kb →+* Kb).comp (algebraMap (PowerParameterSubfield N) Kb) = algebraMap (PowerParameterSubfield N) Kb := by
    ext w
    exact apply_eq_self_of_mem_Fx P hg w.2
  have h1 := Polynomial.hom_eval₂ q (algebraMap (PowerParameterSubfield N) Kb) (g : Kb →+* Kb) y
  rw [e] at h1
  rw [aeval_def]
  have h2 : eval₂ (algebraMap (PowerParameterSubfield N) Kb) y q = 0 := minpoly.aeval _ _
  rw [h2, map_zero] at h1
  exact h1.symm

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

def rr (P : Par₂ N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) :
    G0 N n u P →* GL (Fin n) (kl p) :=
  MonoidHom.mk' (fun g => X⁻¹ * F.rhob g.1 * X) fun a b => by
    rw [show ((a * b : G0 N n u P) : GK) = a.1 * b.1 from rfl, F.mul _ _ a.2 b.2]
    group

lemma conjResidualRep_apply₃ (P : Par₂ N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) (g : G0 N n u P) :
    rr P F X g = X⁻¹ * F.rhob g.1 * X := rfl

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

theorem c0_conj (P : Par₂ N n u) (g : G0 N n u P) {h : G0 N n u P} (h1 : h ∈ C0 P) : g * h * g⁻¹ ∈ C0 P := fun x => by
  obtain ⟨σ', a', z', hσ', -⟩ := (g⁻¹).2
  have ho : ∀ x, (h.1 (kc x)) = kc x := h1
  show g.1 (h.1 (g⁻¹.1 _)) = _
  rw [hσ', ho, ← hσ']; exact ap_inv g.1 _

def GeometricSubgroup₃ (P : Par₂ N n u) : Subgroup (G0 N n u P) where
  carrier := {g | Geo g.1}
  one_mem' := ⟨fun _ => rfl, rfl⟩
  mul_mem' {g h} a b := ⟨(C0 P).mul_mem a.1 b.1, by
    show g.1 (h.1 _) = _
    rw [b.2, a.2]⟩
  inv_mem' {g} a := ⟨(C0 P).inv_mem a.1, by
    show g.1⁻¹ _ = _
    conv_lhs => rw [← a.2]
    exact inv_ap _ _⟩

theorem comm_ge (P : Par₂ N n u) {g h : G0 N n u P} (a : g ∈ C0 P) (b : h ∈ C0 P) : g * h * g⁻¹ * h⁻¹ ∈ GeometricSubgroup₃ P := by
  refine ⟨(C0 P).mul_mem (c0_conj P g b) ((C0 P).inv_mem b), ?_⟩
  obtain ⟨_, _, z, -, -, -, zN, hz⟩ := g.2
  obtain ⟨_, _, w, -, -, -, wN, hw⟩ := h.2
  have a' : ∀ x, (g.1 (kc x)) = kc x := a
  have b' : ∀ x, (h.1 (kc x)) = kc x := b
  have e : g.1 (h.1 tt) = h.1 (g.1 tt) := by rw [hz, hw, map_mul, map_mul, a', b', hz, hw]; ring
  have e2 : ∀ y, (g * h * g⁻¹ * h⁻¹).1 (h.1 (g.1 y)) = g.1 (h.1 y) := fun y => by
    show g.1 (h.1 (g.1⁻¹ (h.1⁻¹ _))) = _
    rw [inv_ap, inv_ap]
  have e3 := e2 tt
  have f : ∀ x, (g * h * g⁻¹ * h⁻¹).1 (kc x) = kc x := (C0 P).mul_mem (c0_conj P g b) ((C0 P).inv_mem b)
  have n0 : h.1 (g.1 tt) = kc (z * w) * tt := by rw [hz, map_mul, b', hw, constant_mul₂, mul_assoc]
  have n1 : kc (z * w) ≠ 0 := fun z0 => by
    have : kc ((z * w) ^ N) = 0 := by rw [constant_pow, z0, zero_pow (by have := P.three; omega)]
    rw [mul_pow, zN, wN, mul_one, constant_one₂] at this
    exact one_ne_zero this
  rw [e, n0, map_mul, f] at e3
  exact mul_left_cancel₀ n1 e3

end TotallyRealModularity.D.o
end
end
