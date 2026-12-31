import Functoriality.SmallRank.GaloisRepresentations.RankOne.AdicHeckeCharacters
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisCrystallinePeriods
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime]
section
variable {k : Type} [Field k] [NumberField k] {χ : Hecke k}
theorem wt_re {a} (h : χ.cusp.Wt a) (w : RP k) (y : ℝˣ) (hy : 0 < (y : ℝ)) :
    (χ.re w y : ℂ) = ((y : ℝ) : ℂ) ^ (-a w.1.embedding 0) := by
  obtain ⟨e, t, x, hx⟩ := char_real _ (χ.re_cont w)
  have := (h w.1.embedding).2
  rw [Cusp.inf, dif_pos (by simpa using w.2)] at this
  simp only [InfinitePlace.mk_embedding, Subtype.coe_eta, χ.parR_cusp LocalCoefficients.locInf w e t x hx] at this
  have : (x : ℂ) + t * Complex.I = (-a w.1.embedding 0 : ℤ) := by simpa [pz, restrictRealParameterToComplex, rhoB] using this
  rw [hx, this, chR, Complex.cpow_intCast, sign_pos hy, abs_of_pos hy]; simp
theorem emb_ne (w : CP k) : ComplexEmbedding.conjugate w.1.embedding ≠ w.1.embedding := fun e =>
  InfinitePlace.not_isReal_iff_isComplex.2 w.2 (InfinitePlace.isReal_iff.2 e)
theorem wt_co {a} (h : χ.cusp.Wt a) (w : CP k) (z : ℂˣ) : (χ.co w z : ℂ) =
    (z : ℂ) ^ (-a w.1.embedding 0) * (starRingEnd ℂ) z ^ (-a (ComplexEmbedding.conjugate w.1.embedding) 0) := by
  obtain ⟨m, u, e, hx⟩ := χ.exists_complexParam_cusp LocalCoefficients.locInf w
  have n := InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have h1 := (h w.1.embedding).2
  have h2 := (h (ComplexEmbedding.conjugate w.1.embedding)).2
  rw [Cusp.inf, dif_neg (by simpa using n), if_pos (by simp)] at h1
  rw [Cusp.inf, dif_neg (by simpa using n), if_neg (by simpa using emb_ne w)] at h2
  simp only [InfinitePlace.mk_embedding, InfinitePlace.mk_conjugate_eq, Subtype.coe_eta, e] at h1 h2
  have h1 : u + m / 2 = -a w.1.embedding 0 := by simpa [pz, rhoB] using h1
  have h2 : u - m / 2 = -a (ComplexEmbedding.conjugate w.1.embedding) 0 := by simpa [antiholomorphicExponents, rhoB] using h2
  generalize a w.1.embedding 0 = A at *
  generalize a (ComplexEmbedding.conjugate w.1.embedding) 0 = B at *
  obtain rfl : m = B - A := by
    have : (m : ℂ) = (B - A : ℤ) := by push_cast; linear_combination h1 - h2
    exact_mod_cast this
  have h3 : 2 * u = (-A - B : ℤ) := by push_cast; linear_combination h1 + h2
  have z0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simp
  have c : (starRingEnd ℂ) z = (‖(z : ℂ)‖ : ℂ) ^ (2 : ℤ) / z := by
    rw [eq_div_iff z.ne_zero, Complex.conj_mul']; norm_cast
  rw [hx, chC, h3, Complex.cpow_intCast, c, div_zpow, div_zpow, ← _root_.zpow_mul, div_mul_eq_mul_div, mul_div_assoc,
    ← zpow_sub₀ z0, mul_div_left_comm, ← zpow_sub₀ z.ne_zero, mul_comm]
  congr 2 <;> ring
theorem iAt_R (v : RP k) (y : ℝˣ) (τ : k →+* ℂ) : (archimedeanComponentAt τ (((Pi.mulSingle v y, 1), 1) : IdeleGroup₄ k) : ℂ) =
    if τ = v.1.embedding then ((y : ℝ) : ℂ) else 1 := by
  unfold archimedeanComponentAt
  by_cases h : (InfinitePlace.mk τ).IsReal
  · rw [dif_pos h]
    change (((Pi.mulSingle v y : AutomorphicRepresentationsGL.RP k → ℝˣ) ⟨_, h⟩ : ℝ) : ℂ) = _
    by_cases e : τ = v.1.embedding
    · rw [if_pos e, show (⟨_, h⟩ : AutomorphicRepresentationsGL.RP k) = v from Subtype.ext (by simp [e])]; simp
    · rw [if_neg e, Pi.mulSingle_eq_of_ne]; simp
      rintro rfl
      exact e (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 h)).symm
  · rw [dif_neg h, if_neg (show ¬ τ = v.1.embedding by rintro rfl; exact h (by simpa using v.2))]
    simp
theorem iAt_C (v : CP k) (z : ℂˣ) (τ : k →+* ℂ) : (archimedeanComponentAt τ (((1, Pi.mulSingle v z), 1) : IdeleGroup₄ k) : ℂ) =
    if τ = v.1.embedding then (z : ℂ) else if τ = ComplexEmbedding.conjugate v.1.embedding then
      (starRingEnd ℂ) z else 1 := by
  have n := InfinitePlace.not_isReal_iff_isComplex.2 v.2
  unfold archimedeanComponentAt
  by_cases h : (InfinitePlace.mk τ).IsReal
  · rw [dif_pos h, if_neg (by rintro rfl; exact n (by simpa using h)), if_neg (by rintro rfl; exact n (by simpa using h))]
    simp
  · rw [dif_neg h]
    change (if (InfinitePlace.mk τ).embedding = τ then RingHom.id ℂ else starRingEnd ℂ)
      ((Pi.mulSingle v z : AutomorphicRepresentationsGL.CP k → ℂˣ) ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ : ℂ) = _
    by_cases e : τ = v.1.embedding
    · subst e; simp
    rw [if_neg e]
    by_cases e' : τ = ComplexEmbedding.conjugate v.1.embedding
    · subst e'; simp [(emb_ne v).symm]
    · rw [if_neg e', Pi.mulSingle_eq_of_ne]; simp
      rintro rfl
      rcases InfinitePlace.embedding_mk_eq τ with a | a
      · exact e a.symm
      · exact e' (by simp [a])
theorem alg_of_loc {a : (k →+* ℂ) → ℤ} (h1 : ∀ (w : RP k) (y : ℝˣ), 0 < (y : ℝ) → (χ.re w y : ℂ) = ((y : ℝ) : ℂ) ^ (-a w.1.embedding))
    (h2 : ∀ (w : CP k) (z : ℂˣ), (χ.co w z : ℂ) =
      (z : ℂ) ^ (-a w.1.embedding) * (starRingEnd ℂ) z ^ (-a (ComplexEmbedding.conjugate w.1.embedding))) : Alg χ a := by
  rintro ⟨⟨x, z⟩, y⟩ (rfl : y = 1) hx
  let μ : IdeleGroup₄ k →* ℂˣ := χ.χ * ∏ τ, archimedeanComponentAt τ ^ a τ
  have e0 : ∀ x, (μ x : ℂ) = χ.χ x * ∏ τ, (archimedeanComponentAt τ x : ℂ) ^ a τ := fun x => by simp [μ]
  let i : (RP k → ℝˣ) →* IdeleGroup₄ k := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
  let j : (CP k → ℂˣ) →* IdeleGroup₄ k := (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)
  have : μ ((x, z), 1) = 1 := by
    rw [show (((x, z), 1) : IdeleGroup₄ k) = i x * j z by simp [i, j], map_mul, ← Finset.univ_prod_mulSingle x,
      ← Finset.univ_prod_mulSingle z, map_prod, map_prod, map_prod, map_prod, Finset.prod_eq_one fun v _ => ?_,
      Finset.prod_eq_one fun v _ => ?_, mul_one]
    · refine Units.ext ((e0 ((1, Pi.mulSingle v (z v)), 1)).trans ?_)
      simp only [iAt_C]
      rw [Finset.prod_eq_mul _ _ (emb_ne v).symm (fun τ _ e => by simp [e.1, e.2]) (by simp) (by simp),
        show (χ.χ ((1, Pi.mulSingle v (z v)), 1) : ℂ) = _ from h2 v (z v)]
      simp [emb_ne v]; field_simp
    · refine Units.ext ((e0 ((Pi.mulSingle v (x v), 1), 1)).trans ?_)
      simp only [iAt_R]
      rw [Finset.prod_eq_single v.1.embedding (fun τ _ e => by simp [e]) (by simp),
        show (χ.χ ((Pi.mulSingle v (x v), 1), 1) : ℂ) = _ from h1 v (x v) (hx v)]
      simp [zpow_ne_zero]
  simpa [μ, mul_eq_one_iff_eq_inv] using this
theorem alg_of_wt {a} (h : χ.cusp.Wt a) : Alg χ fun τ => a τ 0 := alg_of_loc (wt_re h) (wt_co h)
theorem alg_abs (χ : Hecke k) {a} (h : Alg χ a) {r : ℝ} (hr : ∀ x, ‖(χ.χ x : ℂ)‖ = abI x ^ r) (τ) :
    ((a τ + a (ComplexEmbedding.conjugate τ) : ℤ) : ℝ) = -2 * r := by
  have inj : ∀ {s t : ℝ}, (2 : ℝ) ^ s = 2 ^ t → s = t := fun e => (Real.rpow_right_inj (by norm_num) (by norm_num)).1 e
  by_cases t : (InfinitePlace.mk τ).IsReal
  · let v : RP k := ⟨_, t⟩
    have e : v.1.embedding = τ := InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 t)
    have := hr ((Pi.mulSingle v (Units.mk0 2 two_ne_zero), 1), 1)
    rw [h _ rfl fun w => by by_cases c : w = v <;> simp [Pi.mulSingle_apply, c]] at this
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, iAt_R, abI, Pi.mulSingle_apply, apply_ite, e] at this
    rw [Finset.prod_eq_single τ (fun τ _ e => by simp [e]) (by simp)] at this
    have : (2 : ℝ) ^ (-a τ : ℝ) = 2 ^ r := by simpa [← Real.rpow_intCast, Real.rpow_neg] using this
    rw [show ComplexEmbedding.conjugate τ = τ from InfinitePlace.isReal_mk_iff.1 t, ← inj this]; push_cast; ring
  · let v : CP k := ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 t⟩
    have := hr ((1, Pi.mulSingle v (Units.mk0 2 two_ne_zero)), 1)
    rw [h _ rfl fun w => by simp] at this
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, iAt_C] at this
    rw [show abI (K := k) ((1, Pi.mulSingle v (Units.mk0 2 two_ne_zero)), 1) = 2 ^ 2 by
      simp only [abI, Pi.mulSingle_apply, apply_ite]; simp] at this
    rw [Finset.prod_eq_mul _ _ (emb_ne v).symm (fun τ _ e => by simp [e.1, e.2]) (by simp) (by simp)] at this
    have : (2 : ℝ) ^ (-a v.1.embedding - a (ComplexEmbedding.conjugate v.1.embedding) : ℝ) = 2 ^ (2 * r) := by
      rw [Real.rpow_mul (by norm_num), sub_eq_add_neg, Real.rpow_add (by norm_num)]
      simpa [← Real.rpow_intCast, Real.rpow_neg, emb_ne v, map_ofNat] using this
    have := inj this
    rcases InfinitePlace.embedding_mk_eq τ with a | a <;> simp only [v, a] at this <;> push_cast
    · linarith
    · rw [ComplexEmbedding.involutive_conjugate] at this; linarith
end
def wdOf (ι : Ql l ≃+* ℂ) (x : Pt) (μ : x.Kˣ →* ℂˣ) (h : Continuous μ) : WeilDeligneRep₂ x.k x.P (Ql l) 1 where
  ρ := (Matrix.scalar (Fin 1)).toMonoidHom.comp (ι.symm.toMonoidHom.comp ((Units.coeHom ℂ).comp (μ.comp (weilReciprocityMap x))))
  N := 0
  smooth := by
    obtain ⟨ρ, ⟨N, n1, n2⟩, e⟩ := (LocalCoefficients.wlf.rc.ch1 x _).2 ⟨μ, h, rfl⟩
    refine ⟨N, n1, fun g a b => ?_⟩
    have := congrFun e g
    rw [chQ, ch, subgroupExtendByZero_of_mem₂ _ g.2, subgroupExtendByZero_of_mem₂ _ g.2, n2 _ a b] at this
    have : (μ (weilReciprocityMap x g) : ℂ) = 1 := by simpa using this
    simp [this]
  nil := .zero
  rel _ := by simp
theorem wdOf_val (ι : Ql l ≃+* ℂ) (x : Pt) (μ h) (w) : (wdOf ι x μ h).ρ w 0 0 = ι.symm (μ (weilReciprocityMap x w)) := by simp [wdOf]
theorem wdOf_par (ι : Ql l ≃+* ℂ) (x : Pt) (μ h) : ((wdOf ι x μ h).map ι.toRingHom).par = parameterOfQuasicharacter x μ := by
  rw [WeilDeligneTheory.P.par_N0 _ (by simp [WeilDeligneRep₂.map, wdOf]), parameterOfQuasicharacter]
  congr 1
  funext g
  simp only [ch, chQ, subgroupExtendByZero₃]
  split_ifs
  · simp [WeilDeligneRep₂.map, wdOf]
  · rfl
theorem gen_r1 (ν : G → (Ol l)ˣ) (g) : (gen (r1 ν) g).val 0 0 = ((ν g : Ol l) : Ql l) := by simp [gen, TensorProductLifting.dg]
end LocalCoefficients.Gal
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix PadicHodge
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l}
theorem deg_W (hl : (l : Zb) ∈ x.P) (hj : Ind j x.P) {g : Γ l} (hg : g ∈ localGaloisComap j x.k x.P) {a b} (d : Deg g a b) :
    res j g ∈ x.W ∧ (x.q : Ql l) ^ deg x.k x.P (res j g) * l ^ b = l ^ a := by
  let y := ptP ⊥ inferInstance x.P x.max
  have le : y.IsLocalExtension x := ⟨bot_le, rfl⟩
  have q : y.q = l := card_bot (Fact.out : l.Prime) x.max hl
  have i : IsDeg y.k y.P (res j g) (a - b) := ⟨Gal_anti bot_le hg.2, a, b, rfl, fun z => (hj _).2 (by
    rw [show GaloisComparison.qq y.k y.P = l from q]
    have := d (j z) (mem_padicClosureIntegers_iff_norm_le_one₂.1 (Valuation.Integers.mem_of_integral
      (Valuation.integer.integers (Valued.v : Valuation (Ql l) NNReal))
      (x := j z) (map_isIntegral_int j z.isIntegral_coe).tower_top))
    rw [← res_spec, ← map_pow j, ← map_pow j, ← map_sub j] at this
    exact this)⟩
  obtain ⟨e1, f, -, e2, e3, -⟩ := weil.sub _ _ le
  have m : res j g ∈ x.W := e1.ge ⟨(weil.mem y _).2 ⟨_, i⟩, hg.2⟩
  refine ⟨m, ?_⟩
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  rw [e2, q, Nat.cast_pow, ← zpow_natCast, ← _root_.zpow_mul, ← e3 _ m, weil.uniq y _ _ i, zpow_sub₀ l0]
  simp [l0]
structure Blk (x : Pt) (j : Qb →+* Ql l) (A : x.Kˣ → Ql l) (h : ℤ) (L : Γ l → (Ql l)ˣ) (m : Γ l → Ql l) : Prop where
  rep : IsRepL (localGaloisComap j x.k x.P) (c1 L)
  wp : IsPotCrystallineWeilAction (localGaloisComap j x.k x.P) (fun g => L g) m
  ht : IsHodgeTateLocal (localGaloisComap j x.k x.P) (c1 L) ∧ HasHT (localGaloisComap j x.k x.P) (c1 L) 1 {h}
  val : ∀ γ (w : x.W), (w : G) = res j γ → (L γ : Ql l) = A (weilReciprocityMap x w) * m γ
  ine : ∀ γ ∈ localGaloisComap j x.k x.P, Deg γ 0 0 → m γ = 1
def HasBlk (x : Pt) (j : Qb →+* Ql l) (A : x.Kˣ → Ql l) (h : ℤ) : Prop := ∃ L m, Blk x j A h L m
variable {H : Subgroup (Γ l)} {L L' : Γ l → (Ql l)ˣ}
theorem rep_mul (a : IsRepL H (c1 L)) (b : IsRepL H (c1 L')) : IsRepL H (c1 fun g => L g * L' g) := by
  obtain ⟨o, a⟩ := isLocalRep_diagonal_iff.1 a
  obtain ⟨-, b⟩ := isLocalRep_diagonal_iff.1 b
  exact isLocalRep_diagonal_iff.2 ⟨o, fun l => ⟨fun x hx y hy => by
    rw [(a l).1 x hx y hy, (b l).1 x hx y hy, mul_mul_mul_comm], by simpa using (a l).2.fun_mul (b l).2⟩⟩
theorem rep_inv (a : IsRepL H (c1 L)) : IsRepL H (c1 fun g => (L g)⁻¹) := by
  obtain ⟨o, a⟩ := isLocalRep_diagonal_iff.1 a
  exact isLocalRep_diagonal_iff.2 ⟨o, fun l => ⟨fun x hx y hy => by rw [(a l).1 x hx y hy, mul_inv], by
    simpa using (a l).2.fun_inv₀ fun x _ => (L x).ne_zero⟩⟩
theorem HasBlk.mul {A A' h h'} (a : HasBlk x j A h) (b : HasBlk x j A' h') :
    HasBlk x j (fun u => A u * A' u) (h + h') := by
  obtain ⟨L, m, a⟩ := a
  obtain ⟨L', m', b⟩ := b
  obtain ⟨-, -, t⟩ := (local_admissibility_laws l).tens 1 1 _ (c1 L) (c1 L') (c1 fun g => L g * L' g) fun g _ => by
    ext x y
    obtain rfl : x = y := Subsingleton.elim (α := Fin 1) x y
    simp [dgL]
  exact ⟨_, _, rep_mul a.rep b.rep, a.wp.mul b.wp, ⟨(t a.ht.1 b.ht.1).1, by
    simpa using (t a.ht.1 b.ht.1).2 1 _ _ a.ht.2 b.ht.2⟩,
    fun γ w e => by rw [Units.val_mul, a.val γ w e, b.val γ w e, mul_mul_mul_comm],
    fun γ c d => by rw [a.ine γ c d, b.ine γ c d, mul_one]⟩
theorem HasBlk.inv {A h} (a : HasBlk x j A h) : HasBlk x j (fun u => (A u)⁻¹) (-h) := by
  obtain ⟨L, m, a⟩ := a
  obtain ⟨-, -, t⟩ := (local_admissibility_laws l).dual 1 _ (c1 L) (c1 fun g => (L g)⁻¹) fun g _ => by
    ext x y
    simp [dgL, Subsingleton.elim x y]
  exact ⟨_, _, rep_inv a.rep, by simpa using a.wp.inv fun g _ => (L g).ne_zero, ⟨(t a.ht.1).1, by
    simpa using (t a.ht.1).2 1 _ a.ht.2⟩,
    fun γ w e => by rw [Units.val_inv_eq_inv_val, a.val γ w e, mul_inv], fun γ c d => by rw [a.ine γ c d, inv_one]⟩
theorem c1_one : c1 (fun _ : Γ l => 1) = 1 := by
  funext g; ext a b; simp [dgL, Subsingleton.elim a b]
theorem HasBlk.one (hj : Ind j x.P) : HasBlk x j (fun _ => 1) 0 := by
  have o := ((trans l).op _ j x.k hj x.fd).1
  obtain ⟨c, h⟩ := (local_admissibility_laws l).triv 1 _ o
  exact ⟨fun _ => 1, fun _ => 1, c1_one (l := l) ▸ c.1, IsPotCrystallineWeilAction.one o, c1_one (l := l) ▸
    ⟨(local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws l).cris_dR _ _ _ c), h 1⟩, by simp, by simp⟩
theorem HasBlk.zpow {A h} (hj : Ind j x.P) (a : HasBlk x j A h) (n : ℤ) : HasBlk x j (fun u => A u ^ n) (n * h) := by
  have k : ∀ n : ℕ, HasBlk x j (fun u => A u ^ n) (n * h) := fun n => by
    induction n with
    | zero => simpa using HasBlk.one hj
    | succ n ih => simpa [pow_succ, add_mul] using ih.mul a
  cases n with
  | ofNat n => simpa using k n
  | negSucc n => 
    have := (k (n + 1)).inv
    rw [← neg_mul] at this
    simp only [zpow_negSucc]
    exact this
theorem HasBlk.prod {I : Type} (hj : Ind j x.P) (s : Finset I) {A : I → x.Kˣ → Ql l} {h : I → ℤ}
    (a : ∀ i, HasBlk x j (A i) (h i)) : HasBlk x j (fun u => ∏ i ∈ s, A i u) (∑ i ∈ s, h i) := by
  induction s using Finset.induction_on with
  | empty => simpa using HasBlk.one hj
  | insert i s ha ih => simpa [Finset.prod_insert ha, Finset.sum_insert ha] using (a i).mul ih
theorem core (hl : (l : Zb) ∈ x.P) (hj : Ind j x.P) {A h} (B : HasBlk x j A h) (ι : Ql l ≃+* ℂ) {μ : x.Kˣ →* ℂˣ}
    (c : Continuous μ)
    {ν : G → (Ol l)ˣ} (n : TensorProductLifting.IsCh x.D ν) (e : ∀ w : x.W, ((ν w : Ol l) : Ql l) = ι.symm (μ (weilReciprocityMap x w)) * A (weilReciprocityMap x w)) :
    PadicHodge.IsWeilDeligneRepOf (localGaloisComap j x.k x.P) (localPullbackRep j (r1 ν)) (fun γ => subgroupExtendByZero₃ (fun w => (wdOf ι x μ c).ρ w) (res j γ)) 0 ∧
    DeR (localGaloisComap j x.k x.P) (localPullbackRep j (r1 ν)) ∧ HasHT (localGaloisComap j x.k x.P) (localPullbackRep j (r1 ν)) 1 {h} := by
  obtain ⟨L, m, B⟩ := B
  have r0 := ((trans l).rep 1 _ j x.k (r1 ν) hj x.fd).1 (isRep_rankOne_iff_isWeilCharacter.2 n)
  rw [WeilDeligneTheory.A.pullback_diagonal_eq_diagonal] at r0 ⊢
  set ν' : Γ l → (Ql l)ˣ := fun γ => uq l (ν (res j γ))
  have rψ := rep_mul r0 (rep_inv B.rep)
  obtain ⟨N, n1, n2⟩ := (wdOf ι x μ c).smooth
  let U := localGaloisComap j x.k x.P ⊓ (Gal N).comap (res j)
  have o : IsOpen (U : Set (Γ l)) := r0.1.inter ((isOpen_Gal N).preimage ((trans l).inj j).2.1)
  have ev : ∀ γ (w : x.W), (w : G) = res j γ → (ν' γ : Ql l) * (L γ : Ql l)⁻¹ * m γ = ι.symm (μ (weilReciprocityMap x w)) :=
    fun γ w a => by
      have := (L γ).ne_zero
      rw [B.val γ w a] at this ⊢
      rw [show (ν' γ : Ql l) = _ from a ▸ e w]
      field_simp [left_ne_zero_of_mul this, right_ne_zero_of_mul this]
  have iu : ∀ g ∈ U, Deg g 0 0 → ν' g = L g := fun g hg d => Units.ext (by
    have i : res j g ∈ LocalInertiaGroup x.k x.P := ⟨((trans l).ine _ j g hj).2 d, hg.1.2⟩
    have := ev g ⟨_, (weil.le x).1 i⟩ rfl
    rw [← wdOf_val ι x μ c, n2 ⟨_, (weil.le x).1 i⟩ i hg.2, B.ine g hg.1 d, mul_one] at this
    exact (mul_inv_eq_one₀ (L g).ne_zero).1 this)
  have rs : ∀ {L}, IsRepL (localGaloisComap j x.k x.P) (c1 L) → IsRepL U (c1 L) := fun a =>
    ⟨o, fun s hs t ht => a.2.1 s hs.1 t ht.1, a.2.2.mono fun _ h => h.1⟩
  have w1 := (IsPotCrystallineWeilAction.unr (ν := fun g => (ν' g : Ql l) * (L g : Ql l)⁻¹) (inf_le_left : U ≤ _) (rs rψ) (by simp [dgL])
    fun g hg d => Units.ext (by simp [dgL, iu g hg d])).mul B.wp
  have wd := (w1.congr (ν' := fun g => ν' g) (fun g _ => by simp) fun _ _ _ _ _ => rfl).isWD_of_character r0 (by simp [dgL])
    (R := fun γ => subgroupExtendByZero₃ (fun w => (wdOf ι x μ c).ρ w) (res j γ)) fun g hg a b d => by
      rw [subgroupExtendByZero_of_mem₂ _ (deg_W hl hj hg d).1, wdOf_val]; exact (ev g _ rfl).symm
  obtain ⟨V, v1, v2⟩ := ((weilDeligneProperties_holds l).cris _ _ _ _ _ wd).1.2 rfl
  have dr := ((local_admissibility_laws l).desc _ _ _ _ v1 r0).1 ((local_admissibility_laws l).cris_dR _ _ _ v2)
  refine ⟨wd, dr, ?_⟩
  have q := fun L => (local_properties_restrict_iso (H := localGaloisComap j x.k x.P) (local_admissibility_laws l) (ρ := c1 L) (ρ' := c1 L) (X := 1) o inf_le_left
    (by simp)).2.2.2.1
  exact ((q ν' ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ dr)).2 1 _).2
    (((unr_tw (local_admissibility_laws l) (rs r0) (rs B.rep) iu).2.2 (q L B.ht.1).1).2 1 _ (((q L B.ht.1).2 1 _).1 B.ht.2))
def HasLocalBlocksAboveEll (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (a : (k →+* ℂ) → ℤ) : Prop :=
  ∀ P hP j, (l : Zb) ∈ P → Ind j P → HasBlk (ptk k P hP) j
    (fun u => ∏ τ : k →+* ℂ, (lAt (ι.symm.toRingHom.comp τ) (localIdeleEmbedding₂ (ptk k P hP).v u) : Ql l) ^ (-a τ))
    (a (ι.toRingHom.comp (j.comp (algebraMap k Qb))))
variable {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {χ : Hecke k} {a} {ν : G → (Ol l)ˣ}
theorem at_l (h : IsRChar ι χ a ν) (B : HasLocalBlocksAboveEll ι k a) (P hP) (hl : (l : Zb) ∈ P) :
    PadicHodge.deRhamWithHodgeTateWeights 1 l k P (r1 ν) (fun j => {a (ι.toRingHom.comp (j.comp (algebraMap k Qb)))}) ∧
    WDl ι (ptk k P hP) (r1 ν) (parameterOfQuasicharacter (ptk k P hP) (χ.loc _)) ∧
    ((∀ u ∈ CompletionUnits (ptk k P hP).v, χ.loc _ u = 1) → PadicHodge.sst 1 l k P (r1 ν) ∧ PadicHodge.cris 1 l k P (r1 ν)) := by
  have n : TensorProductLifting.IsCh (ptk k P hP).D ν := ⟨fun s hs t ht => h.ch.1 s hs.2 t ht.2, h.ch.2.mono fun _ h => h.2⟩
  have lc : PadicHodge.Loc l k P (r1 ν) := ⟨inferInstance, hP, hl, isRep_rankOne_iff_isWeilCharacter.2 n⟩
  have c := fun j hj => core (x := ptk k P hP) hl hj (B P hP j hl hj) ι (χ.loc_cont _) n (h.loc P hP)
  refine ⟨⟨lc, fun j hj => (c j hj).2⟩, ⟨_, ⟨lc, fun j hj => (c j hj).1⟩, wdOf_par _ _ _ _⟩, fun u => ?_⟩
  have : ∀ j, Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j (r1 ν)) := fun j hj =>
    ((weilDeligneProperties_holds l).cris _ _ _ _ _ (c j hj).1).2.2 rfl _ le_rfl (c j hj).1.1.1 fun g hg d => by
      have i : res j g ∈ LocalInertiaGroup k P := ⟨((trans l).ine _ j g hj).2 d, hg.2⟩
      have m := (weil.le (ptk k P hP)).1 i
      rw [subgroupExtendByZero_of_mem₂ _ m]
      ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, wdOf_val]
      erw [u _ (show od _ = 0 by
        rw [ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, ((weil.ker (ptk k P hP) _ m).1).2 i, neg_zero])]
      simp
  exact ⟨⟨lc, fun j hj => semistable_of_crystalline (this j hj)⟩, lc, this⟩
theorem alg_norm (k : Type) [Field k] [NumberField k] (e : ℤ) : Alg (Hecke.abs k e) fun _ => -e :=
  alg_of_loc (fun w y hy => by
    show ((abI (K := k) ((Pi.mulSingle w y, 1), 1) : ℝ) : ℂ) ^ (e : ℂ) = _
    simp only [abI, Pi.mulSingle_apply, apply_ite]
    simp [abs_of_pos hy]) fun w z => by
    show ((abI (K := k) ((1, Pi.mulSingle w z), 1) : ℝ) : ℂ) ^ (e : ℂ) = _
    simp only [abI, Pi.mulSingle_apply, apply_ite]
    simp [← mul_zpow, Complex.mul_conj']
theorem rc_uniq {ν ν'} (h : IsGaloisCharacterOfHecke ι χ ν) (h' : IsGaloisCharacterOfHecke ι χ ν') : ∀ g ∈ Gal k, ν g = ν' g := fun _ hg =>
  GaloisRepresentationBasics.dense_frob LocalCoefficients.wlf.cheb inferInstance h.1.2.2 h'.1.2.2 ((ae_off l Fact.out).mono fun P hP hl φ hφ =>
    have m : φ⁻¹ ∈ (ptk k P hP).W := inv_mem (Subgroup.subset_closure hφ)
    ι.injective ((h.2 P hP hl ⟨_, m⟩).trans (h'.2 P hP hl ⟨_, m⟩).symm)) hg
theorem rc_abs (e : ℤ) : IsGaloisCharacterOfHecke ι (Hecke.abs k e) fun g => eps l g ^ e :=
  ⟨⟨fun a _ b _ => by simp only [GaloisComparison.eps_mul, mul_zpow], by simp [GaloisComparison.eps_one],
    ((GaloisComparison.eps_cont l).zpow₀ e fun g => .inl (R.eps_ne g)).continuousOn⟩, fun P hP hl w => by
    refine Eq.trans ?_ (La.abs_loc LocalCoefficients.wlf.rc (ptk k P hP) w e).symm
    beta_reduce
    rw [La.eps_W (ptk k P hP) hl w.2, ← _root_.zpow_mul]; simp⟩
end LocalCoefficients.Gal
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime]
theorem pure (x : Pt) {μ : x.Kˣ →* ℂˣ} (c : Continuous μ) {r : ℝ}
    (h : ∀ w : x.W, ‖(μ (weilReciprocityMap x w) : ℂ)‖ = (x.q : ℝ) ^ (deg x.k x.P w * r)) : ∀ a ∈ parameterOfQuasicharacter x μ, a.2 = r := by
  obtain ⟨ρ, ⟨N, n1, n2⟩, e⟩ := (LocalCoefficients.wlf.rc.ch1 x _).2 ⟨μ, c, rfl⟩
  have e1 : ∀ w : x.W, ρ w 0 0 = μ (weilReciprocityMap x w) := fun w => by
    have := congrFun e w
    rw [chQ, ch, subgroupExtendByZero_of_mem₂ _ w.2, subgroupExtendByZero_of_mem₂ _ w.2] at this
    simpa [trace_fin_one] using this.symm
  let ρ' : x.W →* Mat 1 ℂ := MonoidHom.mk ⟨fun w => weilNormHom weil x (-r) w • ρ w, by simp⟩ fun a b => by
    simp [smul_smul, mul_comm]
  have i : IsIrr x.k x.P (ch ρ') := ⟨1, ρ', ⟨N, n1, fun g a b => by
      show nrm x.k x.P (-r) g • ρ g = 1
      rw [n2 g a b, nrm_I weil x _ a, one_smul]⟩,
    ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩, ⟨1, fun g i j => by
      show ‖nrm x.k x.P (-r) g * ρ g i j‖ ≤ 1
      have := (weil.phi x).2.2.1
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, norm_mul, norm_nrm weil, e1, h, ← Real.rpow_add (by positivity)]
      simp⟩, rfl⟩
  have : parameterOfQuasicharacter x μ = {((⟨_, i⟩, 0), r)} := Z_inj weil x (funext fun t => funext fun g => by
    rw [parameterOfQuasicharacter, invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 ⟨ρ, ⟨N, n1, n2⟩, e⟩), Z_single, TwistedIrreducibleInvariant, e]
    simp only [ch, subgroupExtendByZero₃, Pi.mul_apply]
    split_ifs with m
    · have := congrFun (nrm_add weil x (-r) r) g
      rw [show (-r + r : ℂ) = 0 by simp, nrm_zero] at this
      show _ = (nrm x.k x.P (-r) g • ρ ⟨g, m⟩).trace * _ * _
      rw [trace_smul, smul_eq_mul, mul_right_comm _ (trace _), show nrm _ _ _ g * nrm _ _ _ g = 1 from this.symm]
      simp
    · simp)
  rw [this]; simp
variable {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {ψ : Hecke k} {ν : G → (Ol l)ˣ}
theorem wt_uniq {a a'} (h : ψ.cusp.Wt a) (h' : ψ.cusp.Wt a') (τ) : a τ 0 = a' τ 0 := by
  simpa using (h τ).2.symm.trans (h' τ).2
section
variable {K : Type} [Field K] [NumberField K]
theorem archimedeanComponentAt_eq_embeddingComponent (τ) (x : IdeleGroup₃ K) : archimedeanComponentAt τ x = embeddingComponent x τ := by
  unfold archimedeanComponentAt
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [dif_pos (by simpa using w.2), embeddingComponent_real]; ext; simp [coe_uR]
  · rw [dif_neg (by simpa using InfinitePlace.not_isReal_iff_isComplex.2 w.2), embeddingComponent_complex]; ext; simp
  · rw [embeddingComponent_complex_conj, show conjugation₂ w.1.embedding = ComplexEmbedding.conjugate w.1.embedding from rfl,
      dif_neg (by simpa using InfinitePlace.not_isReal_iff_isComplex.2 w.2)]
    ext; simp [unitsConj_val, (emb_ne w).symm]
end
end LocalCoefficients.Gal
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime] {F k : Fld} [NumberField F] [NumberField k] {ι : Ql l ≃+* ℂ} {ψ χ' : Hecke k}
  {χ : Hecke F} {ν : G → (Ol l)ˣ}
theorem tot (p : Plus F k) (φ : F →+* ℂ) : (InfinitePlace.mk φ).IsReal := by
  obtain ⟨φ', h⟩ := La.ext_emb φ
  exact InfinitePlace.isReal_mk_iff.2 (RingHom.ext fun a => by
    simpa [h] using ((p.2.2 a).1 a.2).2 φ')
variable {C : FC 1 → Prop}
theorem par_of_tr (π : FC 1) (t : TRe π) (r : π.π.IsRegularAlgebraic) : HasParallelWeight π := by
  obtain ⟨k, fd, π⟩ := π
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨ψ, rfl⟩ := exists_hecke π
  obtain ⟨a, w⟩ := r
  obtain ⟨r, hr⟩ := ((LocalCoefficients.habs k).2 ψ).1
  obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
  have c : ∀ φ : k →+* ℂ, ComplexEmbedding.conjugate φ = φ := fun φ => @IsTotallyReal.complexEmbedding_isReal _ _ t φ
  refine ⟨a τ, ?_⟩
  convert w using 1
  funext φ i
  have := (alg_abs ψ (alg_of_wt w) hr φ).trans (alg_abs ψ (alg_of_wt w) hr τ).symm
  rw [c, c, Int.cast_inj] at this
  rw [Subsingleton.elim i 0]; omega
end LocalCoefficients.Gal
end
end
