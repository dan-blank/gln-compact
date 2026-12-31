import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part16
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part20
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.N.LimitField₂
open Filter
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v} {a b : ℕ → Ω} {k l : L.K}
omit [Algebra (PadicAlgCl p) Ω]
theorem HasLimitInField.add (h : L.HasLimitInField a k) (h' : L.HasLimitInField b l) : L.HasLimitInField (a + b) (k + l) := ⟨add_mem h.1 h'.1, by rw [← h.2, ← h'.2, ← map_add]; rfl⟩
theorem HasLimitInField.mul (h : L.HasLimitInField a k) (h' : L.HasLimitInField b l) : L.HasLimitInField (a * b) (k * l) := ⟨mul_mem h.1 h'.1, by rw [← h.2, ← h'.2, ← map_mul]; rfl⟩
theorem HasLimitInField.pow (h : L.HasLimitInField a k) (n : ℕ) : L.HasLimitInField (a ^ n) (k ^ n) := ⟨pow_mem h.1 n, by rw [← h.2, ← map_pow]; rfl⟩
theorem hasLimitInField_one : L.HasLimitInField 1 1 := ⟨one_mem _, map_one L.r⟩
theorem HasLimitInField.uq (h : L.HasLimitInField a k) (h' : L.HasLimitInField a l) : k = l := h.2.symm.trans h'.2
theorem HasLimitInField.nrm (h : L.HasLimitInField a k) : Tendsto (fun n => v (a n) ^ p ^ n) L.F (nhds ‖k‖) := h.2 ▸ L.nrm ⟨a, h.1⟩
theorem exists_hasLimitInField_norm_le {C : ℝ} (h : ∀ᶠ n in L.F, v (a n) ^ p ^ n ≤ C) : ∃ k, L.HasLimitInField a k ∧ ‖k‖ ≤ C := ⟨_, ⟨(L.mem a).2 ⟨C, h⟩, rfl⟩, le_of_tendsto (L.nrm _) h⟩
theorem hasLimitInField_zero_of_tendsto (h : Tendsto (fun n => v (a n) ^ p ^ n) L.F (nhds 0)) : L.HasLimitInField a 0 := by
  obtain ⟨k, hk, -⟩ := exists_hasLimitInField_norm_le (h.eventually (ge_mem_nhds one_pos))
  exact norm_eq_zero.1 (tendsto_nhds_unique hk.nrm h) ▸ hk
theorem HasLimitInField.cg (h : L.HasLimitInField a k) (e : ∀ᶠ n in L.F, a n = b n) : L.HasLimitInField b k := by
  have : L.HasLimitInField (b - a) 0 := hasLimitInField_zero_of_tendsto (tendsto_const_nhds.congr' (e.mono fun n hn => by simp [hn, (Fact.out : p.Prime).ne_zero]))
  simpa using h.add this
theorem HasLimitInField.ne (h : L.HasLimitInField a k) (k0 : k ≠ 0) : ∀ᶠ n in L.F, a n ≠ 0 :=
  (h.nrm.eventually (lt_mem_nhds (norm_pos_iff.2 k0))).mono fun n hn e => by simp [e, (Fact.out : p.Prime).ne_zero] at hn
theorem HasLimitInField.inv (h : L.HasLimitInField a k) (k0 : k ≠ 0) : L.HasLimitInField a⁻¹ k⁻¹ := by
  obtain ⟨l, hl, -⟩ := exists_hasLimitInField_norm_le (L := L) (a := a⁻¹) (((h.nrm.inv₀ (norm_ne_zero_iff.2 k0)).eventually (ge_mem_nhds (lt_add_one _))).mono fun n hn => by simpa using hn)
  exact eq_inv_of_mul_eq_one_right (((h.mul hl).cg ((h.ne k0).mono fun n hn => by simp [hn])).uq hasLimitInField_one) ▸ hl
open Classical in
variable (L) in
def lm (a : ℕ → Ω) : L.K := if h : ∃ k, L.HasLimitInField a k then h.choose else 0
theorem HasLimitInField.lm (h : L.HasLimitInField a k) : L.lm a = k := by rw [LimitField₂.lm, dif_pos ⟨k, h⟩]; exact HasLimitInField.uq (Exists.choose_spec (⟨k, h⟩ : ∃ k, L.HasLimitInField a k)) h
end ProPGrothendieck.CurveTowers.U.N.LimitField₂
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {f g : ℕ → T.KK} {k l : L.K} {d : Y.Q}
theorem IsTowerLimit.of {F : ℕ → Ω} (h : L.HasLimitInField F k) (o : ∀ a, F a = ι a (f a) := by intro; simp) : IsTowerLimit L ι f k := by rw [IsTowerLimit, ← funext o]; exact h
theorem IsTowerLimit.add (h : IsTowerLimit L ι f k) (h' : IsTowerLimit L ι g l) : IsTowerLimit L ι (f + g) (k + l) := .of (LimitField₂.HasLimitInField.add h h')
theorem IsTowerLimit.mul (h : IsTowerLimit L ι f k) (h' : IsTowerLimit L ι g l) : IsTowerLimit L ι (f * g) (k * l) := .of (LimitField₂.HasLimitInField.mul h h')
theorem IsTowerLimit.pow (h : IsTowerLimit L ι f k) (n : ℕ) : IsTowerLimit L ι (f ^ n) (k ^ n) := .of (LimitField₂.HasLimitInField.pow h n)
theorem IsTowerLimit.cg (h : IsTowerLimit L ι f k) (o : ∀ᶠ a in L.F, f a = g a) : IsTowerLimit L ι g k := LimitField₂.HasLimitInField.cg h (o.mono fun _ => congrArg _)
theorem IsTowerLimit.uq (h : IsTowerLimit L ι f k) (h' : IsTowerLimit L ι f l) : k = l := LimitField₂.HasLimitInField.uq h h'
theorem tower_action_algebraMap (d : Y.Q) (c : Qb p) : T.af d (algebraMap _ _ c) = algebraMap _ _ c := T.lin.1 d c
theorem tower_mem_fixedField_iff₂ {U : Subgroup Y.Q} {x : T.KK} : x ∈ fx (Qb p) T.af U ↔ ∀ d ∈ U, T.af d x = x := by
  refine ⟨fun h d hd => ?_, fun h => IntermediateField.subset_adjoin _ _ h⟩
  induction h using IntermediateField.adjoin_induction with
  | mem x hx => exact hx d hd
  | algebraMap c => exact tower_action_algebraMap d c
  | add x y _ _ h h' => rw [map_add, h, h']
  | inv x _ h => rw [map_inv₀, h]
  | mul x y _ _ h h' => rw [map_mul, h, h']
variable (ab : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker))
include ab ok
omit ab ok
theorem FamilyLimitCondition.add (h : FamilyLimitCondition t t' e α L f k) (h' : FamilyLimitCondition t t' e α L g l) : FamilyLimitCondition t t' e α L (f + g) (k + l) :=
  ⟨h.1.elim fun a o => h'.1.elim fun b o' => ⟨a + b, (LimitField₂.HasLimitInField.add o o').cg (.of_forall fun _ => by simp)⟩, fun ι o => (h.2 ι o).add (h'.2 ι o)⟩
theorem FamilyLimitCondition.cg (h : FamilyLimitCondition t t' e α L f k) (o : ∀ᶠ a in L.F, f a = g a) : FamilyLimitCondition t t' e α L g k := ⟨h.1, fun ι i => (h.2 ι i).cg o⟩
end ProPGrothendieck.CurveTowers.U.M
