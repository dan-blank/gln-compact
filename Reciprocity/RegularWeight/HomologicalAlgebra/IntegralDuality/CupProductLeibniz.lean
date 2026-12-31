import Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.PlainCupLeibnizRule
variable {D W M N : Type} [AddCommGroup W] [AddCommGroup M] [AddCommGroup N]
def consFixFirst {X : Type} {n : ℕ} (a : D) (g : (Fin (n + 1) → D) → X) : (Fin n → D) → X := fun y => g (Fin.cons a y)

theorem altS_succ_cons {X : Type} [AddCommGroup X] (n : ℕ) (g : (Fin (n + 1) → D) → X) (a : D) (y : Fin (n + 1) → D) :
    alternatingFaceSum (n + 1) g (Fin.cons a y) = g y - alternatingFaceSum n (consFixFirst a g) y := alternatingFaceSum_cons n g a y

theorem consFixFirst_altS {X : Type} [AddCommGroup X] (n : ℕ) (g : (Fin (n + 1) → D) → X) (a : D) :
    consFixFirst a (alternatingFaceSum (n + 1) g) = g - alternatingFaceSum n (consFixFirst a g) := by
  funext y; exact alternatingFaceSum_cons n g a y

theorem altS_zero_apply_eq {X : Type} [AddCommGroup X] (k : (Fin 0 → D) → X) (w : Fin 1 → D) (z : Fin 0 → D) :
    alternatingFaceSum 0 k w = k z := by
  unfold alternatingFaceSum
  rw [Fin.sum_univ_succ]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, pow_zero, one_smul]
  exact congrArg k (Subsingleton.elim _ _)

theorem altS_comp_addMonoidHom {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (n : ℕ) (u : X →+ X') (g : (Fin n → D) → X) :
    alternatingFaceSum n (fun x => u (g x)) = fun x => u (alternatingFaceSum n g x) := by
  funext x; simp [alternatingFaceSum, map_sum, map_zsmul]

variable (B : W →+ M →+ N)
def tupleCupProduct₂ {p q r : ℕ} (h : p + q = r) (f : (Fin (p + 1) → D) → W) (c : (Fin (q + 1) → D) → M) :
    (Fin (r + 1) → D) → N :=
  fun x => B (f (fun i => x ⟨i, by omega⟩)) (c fun i => x ⟨p + i, by omega⟩)

theorem con_cup {p q r : ℕ} (h : p + 1 + q = r + 1) (h' : p + q = r) (f : (Fin (p + 2) → D) → W)
    (c : (Fin (q + 1) → D) → M) (a : D) : consFixFirst a (tupleCupProduct₂ B h f c) = tupleCupProduct₂ B h' (consFixFirst a f) c := by
  funext y
  unfold consFixFirst tupleCupProduct₂
  have e1 : (fun i : Fin (p + 2) => (Fin.cons a y : Fin (r + 2) → D) ⟨i, by omega⟩) =
      Fin.cons a fun i : Fin (p + 1) => y ⟨i, by omega⟩ := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · have e : (⟨(i.succ : Fin (p + 2)), by omega⟩ : Fin (r + 2)) = Fin.succ ⟨i, by omega⟩ := by
        ext; simp
      rw [Fin.cons_succ, e, Fin.cons_succ]
  have e2 : (fun i : Fin (q + 1) => (Fin.cons a y : Fin (r + 2) → D) ⟨p + 1 + i, by omega⟩) =
      fun i : Fin (q + 1) => y ⟨p + i, by omega⟩ := by
    funext i
    have e : (⟨p + 1 + i, by omega⟩ : Fin (r + 2)) = Fin.succ ⟨p + i, by omega⟩ := by
      ext; simp; omega
    rw [e, Fin.cons_succ]
  rw [e1, e2]

theorem cup_sub {p q r : ℕ} (h : p + q = r) (f f' : (Fin (p + 1) → D) → W)
    (c : (Fin (q + 1) → D) → M) : tupleCupProduct₂ B h (f - f') c = tupleCupProduct₂ B h f c - tupleCupProduct₂ B h f' c := by
  funext x; simp [tupleCupProduct₂]

theorem cup_zero_cons {q : ℕ} (h : 0 + q = q) (f : (Fin 1 → D) → W) (c : (Fin (q + 1) → D) → M)
    (a : D) (y : Fin q → D) :
    tupleCupProduct₂ B h f c (Fin.cons a y) = B (f (fun _ => a)) (c (Fin.cons a y)) := by
  unfold tupleCupProduct₂
  have e1 : (fun i : Fin 1 => (Fin.cons a y : Fin (q + 1) → D) ⟨i, by omega⟩) = fun _ => a := by
    funext i
    have e : (⟨(i : ℕ), by omega⟩ : Fin (q + 1)) = 0 := by ext; simp
    rw [e]; rfl
  have e2 : (fun i : Fin (q + 1) => (Fin.cons a y : Fin (q + 1) → D) ⟨0 + i, by omega⟩) = Fin.cons a y := by
    funext i
    congr 1
    ext; simp
  rw [e1, e2]

theorem cup_zero_left {q r : ℕ} (h : 0 + 1 + q = r + 1) (f : (Fin 2 → D) → W) (c : (Fin (q + 1) → D) → M)
    (a : D) (y : Fin (r + 1) → D) (_hq : r = q) :
    tupleCupProduct₂ B h f c (Fin.cons a y) = B (f (Fin.cons a fun _ => y ⟨0, by omega⟩)) (c fun i => y ⟨i, by omega⟩) := by
  unfold tupleCupProduct₂
  have e1 : (fun i : Fin 2 => (Fin.cons a y : Fin (r + 2) → D) ⟨i, by omega⟩) =
      Fin.cons a fun _ => y ⟨0, by omega⟩ := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · have e : (⟨(i.succ : Fin 2), by omega⟩ : Fin (r + 2)) = Fin.succ ⟨0, by omega⟩ := by
        ext; simp
      rw [Fin.cons_succ, e, Fin.cons_succ]
  have e2 : (fun i : Fin (q + 1) => (Fin.cons a y : Fin (r + 2) → D) ⟨0 + 1 + i, by omega⟩) =
      fun i : Fin (q + 1) => y ⟨i, by omega⟩ := by
    funext i
    have e : (⟨0 + 1 + i, by omega⟩ : Fin (r + 2)) = Fin.succ ⟨i, by omega⟩ := by
      ext; simp; omega
    rw [e, Fin.cons_succ]
  rw [e1, e2]

theorem leib (p : ℕ) : ∀ (q r : ℕ) (h : p + q = r) (h₁ : p + 1 + q = r + 1) (h₂ : p + (q + 1) = r + 1)
    (f : (Fin (p + 1) → D) → W) (c : (Fin (q + 1) → D) → M),
    alternatingFaceSum (r + 1) (tupleCupProduct₂ B h f c) = fun x => tupleCupProduct₂ B h₁ (alternatingFaceSum (p + 1) f) c x + (-1 : ℤ) ^ p • tupleCupProduct₂ B h₂ f (alternatingFaceSum (q + 1) c) x := by
  induction p with
  | zero =>
    intro q r h h₁ h₂ f c
    obtain rfl : r = q := by omega
    funext x
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    have hc : consFixFirst a (tupleCupProduct₂ B h f c) = fun z => B (f fun _ => a) (consFixFirst a c z) := by
      funext z; exact cup_zero_cons B h f c a z
    have hd : ∀ w, alternatingFaceSum 0 (consFixFirst a f) w = f fun _ => a := by
      intro w
      rw [altS_zero_apply_eq _ w Fin.elim0]
      unfold consFixFirst
      congr 1
      funext i
      have : i = 0 := Fin.ext (by have := i.isLt; simp)
      simp [this]
    rw [altS_succ_cons r (tupleCupProduct₂ B h f c) a y, hc, altS_comp_addMonoidHom r (B (f fun _ => a)) (consFixFirst a c), cup_zero_left B h₁ _ c a y rfl,
      cup_zero_cons B h₂, altS_succ_cons r c a y, altS_succ_cons 0 f a _, hd]
    have hy : tupleCupProduct₂ B h f c y = B (f (fun _ => y ⟨0, by omega⟩)) (c y) := by
      unfold tupleCupProduct₂
      congr 3
      · funext i
        congr 1
        ext; simp
      · funext i
        congr 1
        ext; simp
    rw [hy]
    have hy' : (fun i : Fin (r + 1) => y ⟨i, by omega⟩) = y := rfl
    rw [hy']
    simp only [pow_zero, one_smul, map_sub, AddMonoidHom.sub_apply]
    abel
  | succ p ih =>
    intro q r h h₁ h₂ f c
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨p + q, by omega⟩
    funext x
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    have hs : p + q = s := by omega
    have e₁ : tupleCupProduct₂ B h₁ (alternatingFaceSum (p + 1 + 1) f) c (Fin.cons a y) = consFixFirst a (tupleCupProduct₂ B h₁ (alternatingFaceSum (p + 1 + 1) f) c) y := rfl
    have e₂ : tupleCupProduct₂ B h₂ f (alternatingFaceSum (q + 1) c) (Fin.cons a y) = consFixFirst a (tupleCupProduct₂ B h₂ f (alternatingFaceSum (q + 1) c)) y := rfl
    rw [altS_succ_cons, con_cup B h hs, ih q s hs h (by omega), e₁, e₂, con_cup B h₁ h, con_cup B h₂ (by omega), consFixFirst_altS,
      cup_sub]
    simp only [Pi.sub_apply, pow_succ, mul_neg, mul_one, neg_smul]
    abel

theorem leib_cl (p q r : ℕ) (h : p + q = r) (h₂ : p + (q + 1) = r + 1)
    (f : (Fin (p + 1) → D) → W) (c : (Fin (q + 1) → D) → M) (hf : alternatingFaceSum (p + 1) f = 0) (x : Fin (r + 2) → D) :
    alternatingFaceSum (r + 1) (tupleCupProduct₂ B h f c) x = (-1 : ℤ) ^ p • tupleCupProduct₂ B h₂ f (alternatingFaceSum (q + 1) c) x := by
  rw [leib B p q r h (by omega) h₂ f c, hf]
  simp [tupleCupProduct₂]
end IntegralDuality.PlainCupLeibnizRule
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc headProd)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.GeometricCupDifferential
open PlainCupLeibnizRule

theorem mem_interiorCohomology_iff_homog_mem_bdy (hE : Elem) {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] (𝒜 : InvariantDownwardFamily Γ Y)
    (M : Rep.{0} T Γ) (n : ℕ) (z : groupCohomology.cocycles M n) :
    groupCohomology.π M n z ∈ InteriorCohomology 𝒜 M n ↔
      homog 𝒜 M n (groupCohomology.iCocycles M n z) ∈ boundary₂ 𝒜.fr InvariantDownwardFamily.emp.fr M n := by
  have h1 := hE.1 Γ (Γ × Y) T 𝒜.fr InvariantDownwardFamily.emp.fr M n
  have h2 := (hE.1 Γ Y T 𝒜 InvariantDownwardFamily.emp M n).2.2.2 z
  obtain ⟨x, hx⟩ := (h1.1 0).1 (map_zero _)
  have h0 : IsCls (0 : coch 𝒜.fr InvariantDownwardFamily.emp.fr M n) 0 := by
    simpa using (h1.2.2.1 0 0 x x hx hx).2.2 0
  rw [InteriorCohomology, LinearMap.mem_ker]
  exact (h1.2.2.1 _ 0 _ 0 h2 h0).1.trans (by rw [sub_zero])

theorem headProd_succ' {Γ : Type} [Group Γ] {n : ℕ} (γ : Fin n → Γ) {j : ℕ} (h : j < n) :
    headProd γ (j + 1) = headProd γ j * γ ⟨j, h⟩ := by
  unfold headProd
  rw [List.prod_take_succ _ _ (by simpa using h)]
  simp

theorem headProd_quot {Γ : Type} [Group Γ] {n : ℕ} (γ : Fin (n + 1) → Γ) :
    ∀ (j : ℕ) (h : j ≤ n), headProd (quot γ) j = (γ 0)⁻¹ * γ ⟨j, by omega⟩
  | 0, _ => by simp [headProd]
  | j + 1, h => by
    rw [headProd_succ' _ (by omega), headProd_quot γ j (by omega)]
    simp [quot, mul_assoc]

section main
variable {Γ Γ' Y Y' T T' R : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
  [CommRing T'] [CommRing R] {𝒜 : InvariantDownwardFamily Γ Y} {𝒜' : InvariantDownwardFamily Γ' Y'} {M : Rep.{0} T Γ} {M' : Rep.{0} T' Γ'}
  {W : Rep.{0} R Γ'}

theorem all_fr_mem (A : Set (Γ' × Y')) : (InvariantDownwardFamily.all : InvariantDownwardFamily Γ' Y').fr.mem A := trivial

abbrev omegaH (Y' : Type) [MulAction Γ' Y'] (b : ℕ) (ω : (Fin b → Γ') → W.V) := homog (InvariantDownwardFamily.all : InvariantDownwardFamily Γ' Y') W b ω

theorem omegaH_val (b : ℕ) (ω : (Fin b → Γ') → W.V) (y : Fin (b + 1) → Γ' × Y') :
    (omegaH Y' b ω).1 y = W.ρ (y 0).1 (ω (quot fun i => (y i).1)) := if_pos (all_fr_mem _)

theorem altS_omegaH_eq_zero (b : ℕ) (ω : (Fin b → Γ') → W.V) (hω : IsCoc W b ω) : alternatingFaceSum (b + 1) (omegaH Y' b ω).1 = 0 := by
  funext y
  have := congrArg (fun f => f.1 y) (homog_d InvariantDownwardFamily.all W b ω)
  simp only [dCo_val, if_pos (all_fr_mem _)] at this
  unfold IsCoc at hω
  rw [this, hω, map_zero]
  rfl

variable (m : Mor 𝒜' InvariantDownwardFamily.emp 𝒜 InvariantDownwardFamily.emp) (B : W.V →+ M.V →+ M'.V)

abbrev cochainPullbackProd (q : ℕ) (Z : coch 𝒜.fr InvariantDownwardFamily.emp.fr M q) := m.fr.pull (𝟙 (Rep.res m.fr.φ M)) q Z

theorem fr_mem_map {n : ℕ} (x : Fin n → Γ' × Y') (hx : 𝒜'.fr.mem (Set.range x)) :
    𝒜.fr.mem (Set.range fun i => m.fr.ψ (x i)) := by
  have := m.fr.hA _ hx
  rwa [← Set.range_comp] at this

theorem key_formula (hB : ∀ γ w v, B (W.ρ γ w) (M.ρ (m.φ γ) v) = M'.ρ γ (B w v)) (b q : ℕ)
    (ω : (Fin b → Γ') → W.V) (zf : (Fin q → Γ) → M.V) (zf' : (Fin (b + q) → Γ') → M'.V)
    (hz : ∀ γ, zf' γ = B (ω fun j => γ (Fin.castAdd q j))
      (M.ρ (m.φ (headProd γ b)) (zf fun i => m.φ (γ (Fin.natAdd b i)))))
    (y : Fin (b + q + 1) → Γ' × Y') (hy : 𝒜'.fr.mem (Set.range y)) :
    (homog 𝒜' M' (b + q) zf').1 y = tupleCupProduct₂ B rfl (omegaH Y' b ω).1 (cochainPullbackProd m q (homog 𝒜 M q zf)).1 y := by
  rw [homog_val, if_pos hy, hz, ← hB]
  simp only [tupleCupProduct₂, omegaH_val, cochainPullbackProd]
  rw [Mor.pull_val]
  rw [if_pos (𝒜'.fr.face y _ hy), homog_val, if_pos (fr_mem_map m _ (𝒜'.fr.face y _ hy))]
  rw [headProd_quot _ b (by omega), ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_left]
  refine congrArg₂ (fun w v => B w v) rfl ?_
  show _ = M.ρ (m.φ (y ⟨b + 0, by omega⟩).1) (zf (quot fun i : Fin (q + 1) => m.φ (y ⟨b + i, by omega⟩).1))
  congr 1
  refine congrArg zf (funext fun i => ?_)
  simp only [quot, map_mul, map_inv]
  rfl

variable (hB : ∀ γ w v, B (W.ρ γ w) (M.ρ (m.φ γ) v) = M'.ρ γ (B w v))
def omegaCupCochain (b q : ℕ) (ω : (Fin b → Γ') → W.V) (g : coch 𝒜'.fr InvariantDownwardFamily.emp.fr (Rep.res m.fr.φ M) q) :
    coch 𝒜'.fr InvariantDownwardFamily.emp.fr M' (b + q) :=
  ⟨fun y => if 𝒜'.fr.mem (Set.range y) then tupleCupProduct₂ B rfl (omegaH Y' b ω).1 g.1 y else 0, fun γ y => by
    simp only [𝒜'.fr.smul_iff]
    split_ifs
    · show B ((omegaH Y' b ω).1 (γ • fun i : Fin (b + 1) => y ⟨i, by omega⟩))
        (g.1 (γ • fun i : Fin (q + 1) => y ⟨b + i, by omega⟩)) = _
      rw [(omegaH Y' b ω).2.1, g.2.1]
      exact hB _ _ _
    · simp,
   fun y h => if_neg (h.resolve_right id)⟩

theorem omegaCupCochain_val (b q : ℕ) (ω : (Fin b → Γ') → W.V) (g : coch 𝒜'.fr InvariantDownwardFamily.emp.fr (Rep.res m.fr.φ M) q)
    (y : Fin (b + q + 1) → Γ' × Y') (hy : 𝒜'.fr.mem (Set.range y)) :
    (omegaCupCochain m B hB b q ω g).1 y = tupleCupProduct₂ B rfl (omegaH Y' b ω).1 g.1 y := if_pos hy

theorem d_omegaCupCochain (b q : ℕ) (ω : (Fin b → Γ') → W.V) (hω : IsCoc W b ω)
    (g : coch 𝒜'.fr InvariantDownwardFamily.emp.fr (Rep.res m.fr.φ M) q)
    (y : Fin (b + q + 1 + 1) → Γ' × Y') (hy : 𝒜'.fr.mem (Set.range y)) :
    (dCo _ _ M' (b + q) (omegaCupCochain m B hB b q ω g)).1 y =
      (-1 : ℤ) ^ b • tupleCupProduct₂ B rfl (omegaH Y' b ω).1 (dCo _ _ _ q g).1 y := by
  rw [dCo_val, if_pos hy]
  have e : alternatingFaceSum (b + q + 1) (omegaCupCochain m B hB b q ω g).1 y = alternatingFaceSum (b + q + 1) (tupleCupProduct₂ B rfl (omegaH Y' b ω).1 g.1) y :=
    Finset.sum_congr rfl fun i _ => by rw [omegaCupCochain_val m B hB b q ω g _ (𝒜'.fr.face y _ hy)]
  rw [e, leib_cl B b q (b + q) rfl rfl _ g.1 (altS_omegaH_eq_zero b ω hω)]
  congr 1
  simp only [tupleCupProduct₂]
  rw [dCo_val, if_pos (𝒜'.fr.face y _ hy)]
end main
end IntegralDuality.GeometricCupDifferential
namespace IntegralDuality
open PlainCupLeibnizRule GeometricCupDifferential

theorem intN3_of (hE : Elem) : InteriorCupNaturality := by
  intro Γ Γ' Y Y' T T' R _ _ _ _ _ _ _ 𝒜 𝒜' M M' W m B b q ω z z' hB hω hz hint
  rw [mem_interiorCohomology_iff_homog_mem_bdy hE] at hint ⊢
  have hk := key_formula m B hB b q ω _ _ hz
  cases q with
  | zero =>
    have h0 : homog 𝒜 M 0 (groupCohomology.iCocycles M 0 z) = 0 := (Submodule.mem_bot _).1 hint
    have e : homog 𝒜' M' (b + 0) (groupCohomology.iCocycles M' (b + 0) z') = 0 := by
      refine Subtype.ext (funext fun y => ?_)
      by_cases hy : 𝒜'.fr.mem (Set.range y)
      · rw [hk y hy, h0, cochainPullbackProd, map_zero]
        simp [tupleCupProduct₂]
      · rw [homog_val, if_neg hy]
        rfl
    rw [e]
    exact zero_mem _
  | succ q =>
    obtain ⟨g, hg⟩ := hint
    have e : homog 𝒜' M' (b + (q + 1)) (groupCohomology.iCocycles M' (b + (q + 1)) z') =
        (-1 : ℤ) ^ b • dCo _ _ M' (b + q) (omegaCupCochain m B hB b q ω (cochainPullbackProd m q g)) := by
      refine Subtype.ext (funext fun y => ?_)
      by_cases hy : 𝒜'.fr.mem (Set.range y)
      · rw [hk y hy, ← hg, cochainPullbackProd, ← Mor.pull_d]
        show _ = (-1 : ℤ) ^ b • (dCo _ _ M' (b + q) (omegaCupCochain m B hB b q ω (cochainPullbackProd m q g))).1 y
        rw [d_omegaCupCochain m B hB b q ω hω _ y hy, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
      · rw [homog_val, if_neg hy]
        show 0 = (-1 : ℤ) ^ b • (dCo _ _ M' (b + q) (omegaCupCochain m B hB b q ω (cochainPullbackProd m q g))).1 y
        rw [dCo_val, if_neg hy, smul_zero]
    rw [e]
    exact ⟨(-1 : ℤ) ^ b • omegaCupCochain m B hB b q ω (cochainPullbackProd m q g), map_zsmul _ _ _⟩
end IntegralDuality
end
end
section
open CategoryTheory
open scoped Classical LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace SiegelStratumSubmodule

theorem siegS_main (hL : RelativeLongExactSequence) (hS : StratumRestrictionSurjective) (hM : MapLaw) (hC : Cmp) : SiegelStratumInteriorClassExtends := by
  intro Γ Γ' Y Y' T _ _ _ _ _ 𝒮 ℬ ℬ' M m I n hm hle hY' hY hK x hx t ht
  let m₀ : Mor (InvariantDownwardFamily.all : InvariantDownwardFamily Γ' Y') InvariantDownwardFamily.emp 𝒮 InvariantDownwardFamily.emp := ⟨m.φ, m.ψ, m.eqv, m.hA, fun _ _ h => h.elim⟩
  let m₁ : Mor (InvariantDownwardFamily.all : InvariantDownwardFamily Γ' Y') InvariantDownwardFamily.emp 𝒮 ℬ := ⟨m.φ, m.ψ, m.eqv, m.hA, fun _ _ h => h.elim⟩
  obtain ⟨i', δ', hex'⟩ := (hL Γ' Y' T ℬ' ℬ' (Rep.res m.φ M)).2 hY'
  obtain ⟨i, δ, hex⟩ := (hL Γ Y T 𝒮 𝒮 M).2 hY
  obtain ⟨c, hc⟩ := ((hex' n).1 x).1 (LinearMap.mem_ker.1 hx)
  obtain ⟨w, hw⟩ := hS Γ Y T 𝒮 ℬ M Γ' Y' InvariantDownwardFamily.all ℬ' m hm n c
  have hδ : δ n (t • relMap (𝒜 := 𝒮) (ℬ := ℬ) (𝒜' := 𝒮) (ℬ' := InvariantDownwardFamily.emp) (fun _ a => a) (fun _ _ h => h.elim) M n w)
      = 0 := by rw [map_smul]; exact hK t ht _
  obtain ⟨z, hz⟩ := ((hex n).2.1 _).1 hδ
  refine ⟨z, ?_⟩
  apply (hC Γ' Y' T ℬ' ℬ' (Rep.res m.φ M) hY' n).1
  have e1 : m₀.fr.map (𝟙 _) n (toBd 𝒮 M n z) =
      toBd InvariantDownwardFamily.all (Rep.res m.φ M) n ((groupCohomology.map m.φ (𝟙 (Rep.res m.φ M)) n).hom z) :=
    hM.2.2 Γ Γ' Y Y' T 𝒮 InvariantDownwardFamily.all M (Rep.res m.φ M) m₀ (𝟙 _) n z
  have c1 : m₁.fr.map (𝟙 (Rep.res m.φ M)) n w = m₀.fr.map (𝟙 _) n
      (relMap (𝒜 := 𝒮) (ℬ := ℬ) (𝒜' := 𝒮) (ℬ' := InvariantDownwardFamily.emp) (fun _ a => a) (fun _ _ h => h.elim) M n w) :=
    hM.2.1 Γ Γ (Γ × Y) (Γ × Y) T 𝒮.fr ℬ.fr 𝒮.fr InvariantDownwardFamily.emp.fr M M
      (Mor.ofLe (𝒜 := 𝒮) (ℬ := ℬ) (𝒜' := 𝒮) (ℬ' := InvariantDownwardFamily.emp) (fun _ a => a) (fun _ _ h => h.elim)).fr (𝟙 M)
      Γ' (Γ' × Y') InvariantDownwardFamily.all.fr InvariantDownwardFamily.emp.fr (Rep.res m.φ M) m₀.fr (𝟙 _) m₁.fr (𝟙 _) (fun _ => rfl) (fun _ => rfl) n w
  have c2 : m₁.fr.map (𝟙 (Rep.res m.φ M)) n w = relMap (𝒜 := InvariantDownwardFamily.all) (ℬ := ℬ') (𝒜' := InvariantDownwardFamily.all)
      (ℬ' := InvariantDownwardFamily.emp) (fun _ a => a) (fun _ _ h => h.elim) (Rep.res m.φ M) n (m.fr.map (𝟙 _) n w) :=
    hM.2.1 Γ Γ' (Γ × Y) (Γ' × Y') T 𝒮.fr ℬ.fr InvariantDownwardFamily.all.fr ℬ'.fr M (Rep.res m.φ M) m.fr (𝟙 _)
      Γ' (Γ' × Y') InvariantDownwardFamily.all.fr InvariantDownwardFamily.emp.fr (Rep.res m.φ M)
      (Mor.ofLe (𝒜 := InvariantDownwardFamily.all) (ℬ := ℬ') (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ a => a) (fun _ _ h => h.elim)).fr (𝟙 _)
      m₁.fr (𝟙 _) (fun _ => rfl) (fun _ => rfl) n w
  rw [← e1, hz, map_smul, map_smul, ← c1, c2, ← hc, (hex' n).2.2.2 c, ← hw]
  rfl

end SiegelStratumSubmodule

namespace SiegelStratumSubmodule
variable {E Γ Γ' V V' : Type} [Field E] [Group Γ] [Group Γ'] [AddCommGroup V] [Module E V] [AddCommGroup V']
  [Module E V'] {σ : Representation E Γ V} {σ' : Representation E Γ' V'}

theorem sub_map (j : V' →ₗ[E] V) (hj : Function.Injective j) (ℓ : ℙ E V') :
    (Projectivization.map j hj ℓ).submodule = ℓ.submodule.map j := by
  induction ℓ using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk, Submodule.map_span,
      Set.image_singleton]

variable (σ σ') in
def lmap (j : V' →ₗ[E] V) (hj : Function.Injective j) : RepresentationLines σ' → RepresentationLines σ := Projectivization.map j hj

theorem sub_lmap (j : V' →ₗ[E] V) (hj : Function.Injective j) (ℓ : RepresentationLines σ') :
    (lmap σ σ' j hj ℓ).sub = ℓ.sub.map j := sub_map j hj ℓ

theorem spn_image_lmap (j : V' →ₗ[E] V) (hj : Function.Injective j) (A : Set (RepresentationLines σ')) :
    spn (lmap σ σ' j hj '' A) = (spn A).map j := by
  unfold spn
  rw [iSup_image, Submodule.map_iSup]
  simp_rw [Submodule.map_iSup, sub_lmap]

theorem sub_le_spn_of_mem₂ {B : Set (RepresentationLines σ)} {ℓ : RepresentationLines σ} (h : ℓ ∈ B) : ℓ.sub ≤ spn B :=
  le_biSup (fun ℓ : RepresentationLines σ => ℓ.sub) h

theorem spanOfLines_le {B : Set (RepresentationLines σ)} {W : Submodule E V} (h : ∀ ℓ ∈ B, ℓ.sub ≤ W) : spn B ≤ W := iSup₂_le h

theorem mem_range (j : V' →ₗ[E] V) (hj : Function.Injective j) (ℓ : RepresentationLines σ) (h : ℓ.sub ≤ LinearMap.range j) :
    ℓ ∈ Set.range (lmap σ σ' j hj) := by
  induction ℓ using Projectivization.ind with
  | h v hv =>
    have hm : v ∈ LinearMap.range j := h (by
      show v ∈ (Projectivization.mk E v hv).submodule
      rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v)
    obtain ⟨v', rfl⟩ := hm
    have hv' : v' ≠ 0 := fun e => hv (by simp [e])
    exact ⟨Projectivization.mk E v' hv', Projectivization.map_mk _ _ _ _⟩

theorem finrank_map (j : V' →ₗ[E] V) (hj : Function.Injective j) (W : Submodule E V') :
    Module.finrank E (W.map j) = Module.finrank E W :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective j hj W)).symm

theorem lmap_smul (φ : Γ' →* Γ) (j : V' →ₗ[E] V) (hj : Function.Injective j)
    (heq : ∀ γ v, j (σ' γ v) = σ (φ γ) (j v)) (γ : Γ') (ℓ : RepresentationLines σ') :
    lmap σ σ' j hj (γ • ℓ) = φ γ • lmap σ σ' j hj ℓ := by
  induction ℓ using Projectivization.ind with
  | h v hv =>
    show Projectivization.map j hj (Projectivization.map (σ' γ) _ (Projectivization.mk E v hv)) =
      Projectivization.map (σ (φ γ)) _ (Projectivization.map j hj (Projectivization.mk E v hv))
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.map_mk, Projectivization.map_mk]
    congr 1
    exact heq γ v

theorem siegU_main : UnitarySiegelStratum₂ := by
  intro E Γ Γ' V V' _ _ _ _ _ _ _ _ _ σ σ' 𝒮 φ j r hφ hj hr heq hmem hrk hst
  have : FiniteDimensional E V' := FiniteDimensional.of_injective j hj
  have hR : Module.finrank E (LinearMap.range j) = r := (LinearMap.finrank_range_of_inj hj).trans hr
  have hsp : ∀ A : Set (RepresentationLines σ'), spn (lmap σ σ' j hj '' A) ≤ LinearMap.range j := fun A => by
    rw [spn_image_lmap]; exact LinearMap.map_le_range
  have htop : ∀ A : Set (RepresentationLines σ'), spn A = ⊤ → spn (lmap σ σ' j hj '' A) = LinearMap.range j := fun A h => by
    rw [spn_image_lmap, h, Submodule.map_top]
  have hlt : ∀ A : Set (RepresentationLines σ'), spn A ≠ ⊤ → Module.finrank E (spn (lmap σ σ' j hj '' A)) < r := fun A h => by
    rw [spn_image_lmap, finrank_map j hj, ← hr]; exact Submodule.finrank_lt h
  refine ⟨⟨φ, lmap σ σ' j hj, lmap_smul φ j hj heq, fun A _ => 𝒮.down _ _ (hsp A) hmem,
    fun A _ hA => ⟨𝒮.down _ _ (hsp A) hmem, ?_⟩⟩, rfl, hφ, Projectivization.map_injective j hj, fun _ _ => trivial,
    ?_, ?_, ?_⟩
  · rw [← Module.finrank_eq_rank]; exact_mod_cast hlt A hA
  · intro A h htA
    have h2 := h.2
    rw [htop A htA, ← Module.finrank_eq_rank, hR] at h2
    exact lt_irrefl _ h2
  · intro A γ _ _ hA hsub
    have htA : spn A = ⊤ := not_not.1 hA
    apply hst
    have h1 : spn ((γ • ·) '' (lmap σ σ' j hj '' A)) ≤ LinearMap.range j := spanOfLines_le fun ℓ hℓ => by
      obtain ⟨ℓ', rfl⟩ := hsub hℓ
      rw [sub_lmap]; exact LinearMap.map_le_range
    rw [spn_image_smul, htop A htA] at h1
    exact Submodule.eq_of_le_of_finrank_eq h1 (finrank_map (σ γ) (rep_inj σ γ) _)
  · intro A B _ hA hAB hB
    have htA : spn A = ⊤ := not_not.1 hA
    have h1 : LinearMap.range j ≤ spn B := (htop A htA).symm.le.trans (biSup_mono hAB)
    have h2 : spn B = LinearMap.range j := (Submodule.eq_of_le_of_finrank_le h1 (by rw [hR]; exact hrk _ hB)).symm
    intro ℓ hℓ
    exact mem_range j hj ℓ (h2 ▸ sub_le_spn_of_mem₂ hℓ)

end SiegelStratumSubmodule

theorem siegS_of (hE : Elem) (hL : RelativeLongExactSequence) (hS : StratumRestrictionSurjective) (hM : MapLaw) (hC : Cmp) : SiegelStratumInteriorClassExtends :=
  SiegelStratumSubmodule.siegS_main hL hS hM hC

theorem siegU : UnitarySiegelStratum₂ := SiegelStratumSubmodule.siegU_main

end IntegralDuality
end

end
section
open CategoryTheory
open ArithmeticGroupCohomology (Induces)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace InteriorClassExistence
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ}

theorem cls_iff (hE : Elem) {n : ℕ} {f f' : coch 𝒜 ℬ M n} {x x' : Hy 𝒜 ℬ M n} (h : IsCls f x)
    (h' : IsCls f' x') : x = x' ↔ f - f' ∈ boundary₂ 𝒜 ℬ M n :=
  ((hE.1 Γ Y T 𝒜 ℬ M n).2.2.1 f f' x x' h h').1

theorem cls_exists (hE : Elem) {n : ℕ} (x : Hy 𝒜 ℬ M n) : ∃ f, IsCls f x := (hE.1 Γ Y T 𝒜 ℬ M n).2.1 x

theorem cls_smul (hE : Elem) {n : ℕ} {f : coch 𝒜 ℬ M n} {x : Hy 𝒜 ℬ M n} (h : IsCls f x) (t : T) :
    IsCls (t • f) (t • x) :=
  ((hE.1 Γ Y T 𝒜 ℬ M n).2.2.1 f f x x h h).2.2 t

theorem cls_zero (hE : Elem) (n : ℕ) : IsCls (0 : coch 𝒜 ℬ M n) 0 := by
  obtain ⟨f, hf⟩ := cls_exists hE (0 : Hy 𝒜 ℬ M n)
  simpa using cls_smul hE hf 0

theorem cls_unique (hE : Elem) {n : ℕ} {f : coch 𝒜 ℬ M n} {x x' : Hy 𝒜 ℬ M n} (h : IsCls f x)
    (h' : IsCls f x') : x = x' :=
  (cls_iff hE h h').2 (by rw [sub_self]; exact Submodule.zero_mem _)

theorem cls_eq_zero (hE : Elem) {n : ℕ} {f : coch 𝒜 ℬ M n} {x : Hy 𝒜 ℬ M n} (h : IsCls f x) :
    x = 0 ↔ f ∈ boundary₂ 𝒜 ℬ M n := by
  simpa using cls_iff hE h (cls_zero hE n)

theorem cls_homog (hE : Elem) (𝒜 : InvariantDownwardFamily Γ Y) (n : ℕ) (z : groupCohomology.cocycles M n) :
    IsCls (homog 𝒜 M n (groupCohomology.iCocycles M n z)) (toBd 𝒜 M n (groupCohomology.π M n z)) :=
  (hE.1 Γ Y T 𝒜 InvariantDownwardFamily.emp M n).2.2.2 z

end InteriorClassExistence

theorem pi_mem_interiorCohomology_iff_mem_bdy {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {M : Rep.{0} T Γ} (hE : Elem)
    (𝒜 : InvariantDownwardFamily Γ Y) {n : ℕ} (z : groupCohomology.cocycles M n) :
    groupCohomology.π M n z ∈ InteriorCohomology 𝒜 M n ↔
      homog 𝒜 M n (groupCohomology.iCocycles M n z) ∈ boundary₂ 𝒜.fr InvariantDownwardFamily.emp.fr M n := by
  rw [InteriorCohomology, LinearMap.mem_ker]
  exact InteriorClassExistence.cls_eq_zero hE (InteriorClassExistence.cls_homog hE 𝒜 n z)


namespace InteriorClassExistence

theorem int1 (hE : Elem) (hS : Semi) : InteriorMapNaturality := by
  intro Γ Γ' Y Y' T T' _ _ _ _ _ _ 𝒜 𝒜' M M' m b n β hb hI x hx
  induction x using groupCohomology_induction_on with | h z => ?_
  obtain ⟨z', hz', hβ⟩ := hI z
  rw [hβ]
  obtain ⟨β', h1, -, -⟩ := hS Γ Γ' (Γ × Y) (Γ' × Y') T T' 𝒜.fr InvariantDownwardFamily.emp.fr 𝒜'.fr InvariantDownwardFamily.emp.fr M M' m.fr b n hb
  have h0 : toBd 𝒜 M n (groupCohomology.π M n z) = 0 := LinearMap.mem_ker.1 hx
  have hc := cls_homog hE 𝒜 n z
  rw [h0] at hc
  have h2 := h1 _ _ (homog 𝒜' M' n (groupCohomology.iCocycles M' n z')) hc (fun y hy => by
    have hA := m.fr.hA _ hy
    rw [homog_val, homog_val, if_pos hy, if_pos (show 𝒜.fr.mem (Set.range fun i => m.fr.ψ (y i)) by
      rw [← Set.range_comp] at hA; exact hA), hz']
    have hq : (fun i => m.φ (quot (fun i => (y i).1) i)) = quot fun i => (m.fr.ψ (y i)).1 := by
      funext i; simp [quot, Mor.fr]
    rw [hq, ← hb]
    rfl)
  rw [map_zero] at h2
  exact LinearMap.mem_ker.2 (cls_unique hE (cls_homog hE 𝒜' n z') h2)

theorem int2 (hE : Elem) (hL : CoefficientLongExactSequence) : InteriorConnectingNaturality := by
  intro Γ Y T _ _ _ 𝒜 X hX n x hx
  induction x using groupCohomology_induction_on with | h z0 => ?_
  have hsurj : Function.Surjective X.g.hom := (Rep.epi_iff_surjective X.g).1 hX.epi_g
  have hex : LinearMap.range X.f.hom.toLinearMap = LinearMap.ker X.g.hom.toLinearMap :=
    (hX.exact.map (forget₂ (Rep T Γ) (ModuleCat T))).moduleCat_range_eq_ker
  choose s hs using hsurj
  set z : (Fin n → Γ) → X.X₃ := groupCohomology.iCocycles X.X₃ n z0 with hzdef
  have hz : (groupCohomology.inhomogeneousCochains X.X₃).d n (n + 1) z = 0 := by
    have := congrArg (fun φ => φ z0) ((groupCohomology.inhomogeneousCochains X.X₃).iCycles_d n (n + 1))
    simpa using this
  let y : (Fin n → Γ) → X.X₂ := fun γ => s (z γ)
  have hy : (groupCohomology.cochainsMap (MonoidHom.id Γ) X.g).f n y = z := by
    funext γ; exact hs (z γ)
  have gdy : ∀ γ, X.g.hom ((groupCohomology.inhomogeneousCochains X.X₂).d n (n + 1) y γ) = 0 := fun γ => by
    have h3 : (groupCohomology.inhomogeneousCochains X.X₃).d n (n + 1) z γ = 0 := by rw [hz]; rfl
    rw [← h3]
    simp only [groupCohomology.inhomogeneousCochains, CochainComplex.of_d, inhomogeneousCochains.d_hom_apply, map_add, map_sum,
      map_smul, Rep.hom_comm_apply, y, hs]
  have hw : ∀ γ, ∃ a, X.f.hom a = (groupCohomology.inhomogeneousCochains X.X₂).d n (n + 1) y γ := fun γ => by
    have : (groupCohomology.inhomogeneousCochains X.X₂).d n (n + 1) y γ ∈ LinearMap.range X.f.hom.toLinearMap := by
      rw [hex]; exact gdy γ
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha⟩
  choose w hw' using hw
  have hx' : X.f.hom ∘ w = (groupCohomology.inhomogeneousCochains X.X₂).d n (n + 1) y := funext hw'
  have key := groupCohomology.δ_apply hX rfl z hz y hy w hx'
  have e : ∀ h, groupCohomology.cocyclesMk z h = z0 := fun h => by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles X.X₃ n)).1 inferInstance
    rw [groupCohomology.iCocycles_mk]
  rw [e] at key
  rw [key, InteriorCohomology, LinearMap.mem_ker]
  have hc1 := cls_homog hE 𝒜 (n + 1) (groupCohomology.cocyclesMkOfCompEqD hX hx')
  have hi : groupCohomology.iCocycles X.X₁ (n + 1) (groupCohomology.cocyclesMkOfCompEqD hX hx') = w :=
    groupCohomology.iCocycles_mk _ _
  rw [hi] at hc1
  obtain ⟨δ', -, hδ⟩ := hL Γ Y T 𝒜 InvariantDownwardFamily.emp X hX
  have h0 : toBd 𝒜 X.X₃ n (groupCohomology.π X.X₃ n z0) = 0 := LinearMap.mem_ker.1 hx
  have hcz := cls_homog hE 𝒜 n z0
  rw [h0] at hcz
  simp only [groupCohomology.inhomogeneousCochains, CochainComplex.of_d] at hw'
  have hk := (hδ n).2.2.2 _ _ (homog 𝒜 X.X₂ n y) (homog 𝒜 X.X₁ (n + 1) w) hcz (fun yy => ?_) (fun yy => ?_)
  · rw [map_zero] at hk
    exact cls_unique hE hc1 hk
  · rw [homog_val, homog_val]
    split_ifs
    · rw [Rep.hom_comm_apply]
      exact congrArg _ (hs _)
    · exact map_zero _
  · rw [homog_d, homog_val, homog_val]
    split_ifs
    · rw [Rep.hom_comm_apply, hw']
    · exact map_zero _

end InteriorClassExistence
end IntegralDuality
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality

theorem intN1_of (hE : Elem) (hS : Semi) : InteriorMapNaturality := InteriorClassExistence.int1 hE hS

theorem intN2_of (hE : Elem) (hL : CoefficientLongExactSequence) : InteriorConnectingNaturality := InteriorClassExistence.int2 hE hL

end IntegralDuality

end
end
