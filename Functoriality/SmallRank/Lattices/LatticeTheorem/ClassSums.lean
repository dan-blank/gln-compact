import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Functoriality.SmallRank.RepresentationTheory.BasedRings.IntegerGrading
import Functoriality.SmallRank.Lattices.LatticeTheorem.DescentStep
import Functoriality.SmallRank.RepresentationTheory.BasedRings.SeparatingLinearForm
import Functoriality.SmallRank.Lattices.LatticeTheorem.LevelInduction
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelFatouLimit
variable {n : ℕ} {L L' : Lev n} (S : PreLevelTowerStep L.toLv0 L'.toLv0)

def Y (g : L.B → ℝ≥0∞) (j : ℤ) (c : L'.B) : ℝ≥0∞ :=
  ∑' w, if L.h S.x w = j then g w * S.classMultiplicity₂ w c else 0

theorem tsum_nat {B : Type} (s : Finset B) (f : B → ℕ) (hf : ∀ e, e ∉ s → f e = 0) :
    ∑' e, (f e : ℝ≥0∞) = ((∑ e ∈ s, f e : ℕ) : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := s) (fun e he => by rw [hf e he]; simp)]
  push_cast; rfl

theorem N_comm (a c e : L.B) : L.N a c e = L.N c a e := by
  unfold Lv0.N; rw [mul_comm]

variable {S}

theorem top_sum (hD : Der) (hk : S.Ok) (a : L.B) (d : W n) (hd : d S.x = 0) :
    (L.bt a (d + L.h S.x a • er S.x) : ℝ≥0∞) = ∑' c, (S.classMultiplicity₂ a c : ℝ≥0∞) * L'.bt c d := by
  have h6 := (hD n L.toLv0 L'.toLv0 S hk).2.2.2.2.2.1 a d hd
  have h7 : L.bt a (d + L.h S.x a • er S.x) = ∑ c ∈ (L'.𝓑.b.repr (S.cl a)).support, S.classMultiplicity₂ a c * L'.bt c d := by
    exact_mod_cast h6
  rw [h7]
  have := tsum_nat (L'.𝓑.b.repr (S.cl a)).support (fun c => S.classMultiplicity₂ a c * L'.bt c d) (fun c hc => by
    have : S.classMultiplicity₂ a c = 0 := by
      unfold PreLevelTowerStep.classMultiplicity₂
      rw [Finsupp.notMem_support_iff.1 hc]; rfl
    simp [this])
  rw [← this]
  exact tsum_congr fun c => by push_cast; rfl

theorem tsum_classSum_mul_weightMult (hD : Der) (hk : S.Ok) (g : L.B → ℝ≥0∞) (j : ℤ) (d : W n) (hd : d S.x = 0) :
    ∑' c, Y S g j c * L'.bt c d = ∑' w, if L.h S.x w = j then g w * L.bt w (d + j • er S.x) else 0 := by
  unfold Y
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  by_cases hw : L.h S.x w = j
  · subst hw
    simp only [if_true]
    rw [top_sum hD hk w d hd, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun c => by rw [mul_assoc]
  · simp [hw]

structure ConsecutiveElementProperties (S : PreLevelTowerStep L.toLv0 L'.toLv0) (A Ap : L.B) (j : ℤ) : Prop where
  hA : L.h S.x A = j
  hAp : L.h S.x Ap = j + 1
  hN : ∀ w, L.h S.x w = j + 1 → L.N S.y A w = if w = Ap then 1 else 0

section
variable (h0 : LevelHeightBasicFacts) (h1 : LevelSaturationBase) (hk : S.Ok) {A Ap : L.B} {j : ℤ} (P : ConsecutiveElementProperties S A Ap j)
include h0 h1 hk P

theorem hy1 : L.h S.x S.y = 1 := hk.hy

theorem N_lvl {a c e : L.B} (hN : L.N a c e ≠ 0) : L.h S.x e ≤ L.h S.x a + L.h S.x c :=
  (h0 n L.toLv0 S.x).1 a c e (Nat.pos_of_ne_zero hN)

end
end LevelFatouLimit
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelFatouLimit
variable {n : ℕ} {L L' : Lev n} {S : PreLevelTowerStep L.toLv0 L'.toLv0}

theorem coeff_mul' (f g : IntLaurentPolynomialRing n) (D : W n) :
    (g * f).coeff D = ∑ w ∈ f.coeff.support, f.coeff w * g.coeff (D - w) := by
  conv_lhs => rw [eq_sum_smul_laurentMonomial f]
  rw [Finsupp.sum, Finset.mul_sum]
  have : ∀ s : Finset (W n), (∑ w ∈ s, g * (f.coeff w • laurentMonomial₃ w)).coeff D =
      ∑ w ∈ s, (g * (f.coeff w • laurentMonomial₃ w)).coeff D := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  rw [this]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm g, coeff_laurentMonomial_mul]

theorem coeff_tsum (h0 : LevelHeightBasicFacts) (x : Fin n) (a c : L.B) (D : W n) :
    ∑' e, (L.N a c e : ℝ≥0∞) * L.bt e D = (((L.β (L.𝓑.b a) * L.β (L.𝓑.b c)).coeff D).toNat : ℝ≥0∞) := by
  have h3 := (h0 n L.toLv0 x).2.2.1 a c D
  have h4 : ((L.β (L.𝓑.b a) * L.β (L.𝓑.b c)).coeff D).toNat =
      ∑ e ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support, L.N a c e * L.bt e D := by
    rw [← h3]
    have : (∑ e ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support, (L.N a c e : ℤ) * L.bt e D) =
      ((∑ e ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support, L.N a c e * L.bt e D : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  rw [h4, ← tsum_nat]
  · exact tsum_congr fun e => by push_cast; rfl
  · intro e he
    have : L.N a c e = 0 := by
      unfold Lv0.N
      rw [Finsupp.notMem_support_iff.1 he]; rfl
    simp [this]

def mY (S : PreLevelTowerStep L.toLv0 L'.toLv0) (i : Fin n) : ℕ := L.bt S.y (er i)

theorem coeff_y (h1 : LevelSaturationBase) (hk : S.Ok) (A : L.B) (D : W n) :
    ((L.β (L.𝓑.b A) * L.β (L.𝓑.b S.y)).coeff D).toNat =
      L.bt A (D - er S.x) + ∑ i ∈ L.I.erase S.x, mY S i * L.bt A (D - er i) := by
  have hb : L.bt S.y (er S.x) ≠ 0 := (LevelAdjacencyFiniteness.weightMult_ne_zero_iff L.toLv0 _ _).2 hk.yx
  obtain ⟨-, hy1, hy2, -⟩ := h1 n L S.x S.y hk.xI hk.one_le_T_unit hb
  have hsub : (L.β (L.𝓑.b S.y)).coeff.support ⊆ L.I.image er := by
    intro w hw
    have hw' : L.bt S.y w ≠ 0 := (LevelAdjacencyFiniteness.weightMult_ne_zero_iff L.toLv0 _ _).2 (Finsupp.mem_support_iff.1 hw)
    have := hy2 w
    by_cases hex : ∃ i ∈ L.I, w = er i
    · obtain ⟨i, hi, rfl⟩ := hex
      exact Finset.mem_image_of_mem _ hi
    · rw [if_neg hex] at this; omega
  have hz : (L.β (L.𝓑.b A) * L.β (L.𝓑.b S.y)).coeff D =
      ∑ i ∈ L.I, (mY S i : ℤ) * (L.bt A (D - er i) : ℤ) := by
    rw [coeff_mul', Finset.sum_subset hsub (fun w _ hw => by
      rw [Finsupp.notMem_support_iff.1 hw, zero_mul]),
      Finset.sum_image (fun a _ b _ h => basisWeight_injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LevelAdjacencyFiniteness.weightMult_cast, mY, LevelAdjacencyFiniteness.weightMult_cast]
  rw [hz, ← Finset.add_sum_erase _ _ hk.xI]
  have : (mY S S.x) = 1 := hy1
  rw [this]
  have e : (1 : ℕ) * L.bt A (D - er S.x) + ∑ i ∈ L.I.erase S.x, mY S i * L.bt A (D - er i) =
    L.bt A (D - er S.x) + ∑ i ∈ L.I.erase S.x, mY S i * L.bt A (D - er i) := by rw [one_mul]
  rw [← e]
  have : ((1 : ℕ) : ℤ) * (L.bt A (D - er S.x) : ℤ) + ∑ i ∈ L.I.erase S.x, (mY S i : ℤ) * (L.bt A (D - er i) : ℤ) =
    ((1 * L.bt A (D - er S.x) + ∑ i ∈ L.I.erase S.x, mY S i * L.bt A (D - er i) : ℕ) : ℤ) := by push_cast; rfl
  rw [this, Int.toNat_natCast]

theorem D_x {d : W n} {x : Fin n} (hd : d x = 0) (j : ℤ) : (d + j • er x) x = j := by
  simp [er, hd]

section
variable (h0 : LevelHeightBasicFacts) (h1 : LevelSaturationBase) (hk : S.Ok) (hD : Der) {A Ap : L.B} {j : ℤ} (P : ConsecutiveElementProperties S A Ap j)
include h0 h1 hk hD P

theorem F (d : W n) (hd : d S.x = 0) :
    (∑' c, Y S (fun w => (L.N A S.y w : ℝ≥0∞)) j c * L'.bt c d) + L.bt Ap (d + j • er S.x) =
      (L.bt A (d + j • er S.x - er S.x) : ℝ≥0∞) +
        ((∑ i ∈ L.I.erase S.x, mY S i * L.bt A (d + j • er S.x - er i) : ℕ) : ℝ≥0∞) := by
  have hc := coeff_tsum (L := L) h0 S.x A S.y (d + j • er S.x)
  rw [coeff_y h1 hk] at hc
  push_cast at hc
  have hcast : ((L.bt A (d + j • er S.x - er S.x) : ℝ≥0∞) +
        ((∑ i ∈ L.I.erase S.x, mY S i * L.bt A (d + j • er S.x - er i) : ℕ) : ℝ≥0∞)) =
      (L.bt A (d + j • er S.x - er S.x) : ℝ≥0∞) + ∑ i ∈ L.I.erase S.x, (mY S i : ℝ≥0∞) * (L.bt A (d + j • er S.x - er i) : ℝ≥0∞) := by
    push_cast; rfl
  rw [hcast, ← hc, tsum_classSum_mul_weightMult hD hk _ _ _ hd]
  have hp : ∀ e, (L.N A S.y e : ℝ≥0∞) * L.bt e (d + j • er S.x) =
      (if L.h S.x e = j then (L.N A S.y e : ℝ≥0∞) * L.bt e (d + j • er S.x) else 0) +
      (if e = Ap then (L.bt Ap (d + j • er S.x) : ℝ≥0∞) else 0) := by
    intro e
    by_cases he : L.h S.x e = j
    · have : e ≠ Ap := fun h => by have := P.hAp; rw [← h, he] at this; omega
      rw [if_pos he, if_neg this, add_zero]
    · by_cases heA : e = Ap
      · subst heA
        rw [if_neg he, if_pos rfl, zero_add, N_comm, P.hN e P.hAp]
        simp
      · rw [if_neg he, if_neg heA, add_zero]
        rcases lt_trichotomy (L.h S.x e) (j + 1) with hl | hl | hl
        · have : L.bt e (d + j • er S.x) = 0 := by
            by_contra hne
            have := (h0 n L.toLv0 S.x).2.1 e |>.2 _ hne
            rw [D_x hd] at this
            omega
          rw [this, Nat.cast_zero, mul_zero]
        · rw [N_comm, P.hN e hl, if_neg heA]; simp
        · have : L.N A S.y e = 0 := by
            by_contra hne
            have := N_lvl h0 h1 hk P hne
            rw [hy1 h0 h1 hk P, P.hA] at this
            omega
          simp [this]
  rw [tsum_congr hp, ENNReal.tsum_add, tsum_ite_eq]

end

end LevelFatouLimit
end SchurFunctorLifts.LL
end
end
