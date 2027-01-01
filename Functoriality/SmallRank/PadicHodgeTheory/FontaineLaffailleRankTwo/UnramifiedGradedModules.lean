import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLiftsIrreducible
import Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
section
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {N n : ℕ}
structure Per (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p A) : Prop where
  add : ∀ a b, d (a * b) = d a + d b
  idem : CompleteOrthogonalIdempotents ε
  phi : ∀ a, (mφ p A).R (ε a) = ε (a + 1)
  gal : ∀ g a, (mσ A g).R (ε a) = ε (a + d g)
def GrW {B : Type} [CommRing B] (d : Γ p → ZMod f) (gr : Fin N → ZMod f) (W : Γ p → GL (Fin N) B) : Prop :=
  ∀ g i j, gr i ≠ gr j + d g → (W g).val i j = 0
def GrX {B : Type} [CommRing B] (γ : Fin N → ZMod f) (X : GL (Fin N) B) : Prop := ∀ i j, γ i ≠ γ j + 1 → X.val i j = 0
def GrY (ε : ZMod f → AinfWithCoefficients p A) (gr γ : Fin N → ZMod f) (Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) : Prop :=
  ∀ i j, ε (gr i + γ j) * Y i j = Y i j
structure IsGradedFontaineLaffaille (h : ℕ) (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p A) (gr γ : Fin N → ZMod f) (X : GL (Fin N) A)
    (μ : Fin N → ℕ) (W : Γ p → GL (Fin N) A) (Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) : Prop where
  per : Per d ε
  fl : IsFontaineLaffaille h X μ W Y
  x : GrX γ X
  w : GrW d gr W
  y : GrY ε gr γ Y
abbrev rd (E : PadicCoeffField p) : OE E →ₐ[ℤ_[p]] OE E ⧸ maximalIdeal (OE E) := Ideal.Quotient.mkₐ ℤ_[p] (maximalIdeal (OE E))
def One {E : PadicCoeffField p} (M : GL (Fin N) (OE E)) : Prop := ∀ i j, (M.val - 1) i j ∈ maximalIdeal (OE E)
end
variable (p : ℕ) [Fact p.Prime]
def UnramifiedPeriods : Prop := (∀ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) → (∀ g, Deg g 0 0 → g ∈ H) →
    ∃ (f : ℕ) (_ : NeZero f) (d : Γ p → ZMod f) (E : PadicCoeffField p) (ε : ZMod f → AinfWithCoefficients p (OE E)), FiniteDimensional ℚ_[p] E ∧
      Per d ε ∧ Function.Surjective d ∧ ∀ g, g ∈ H ↔ d g = 0) ∧
  ∀ (f : ℕ) [NeZero f] (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A')
    (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p A), Per d ε → Per d fun a => (mx x).R (ε a)
def GradedDataPushAndLift : Prop := ∀ (f N h : ℕ) [NeZero f] (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
  (x : A →ₐ[ℤ_[p]] A') (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p A) (gr γ : Fin N → ZMod f) (X : GL (Fin N) A) μ,
  IsFiniteLocalPadicAlgebra p A → h + 2 ≤ p →
  (∀ W Y, IsGradedFontaineLaffaille h d ε gr γ X μ W Y → IsGradedFontaineLaffaille h d (fun a => (mx x).R (ε a)) gr γ (GeneralLinearGroup.map x.toRingHom X) μ
    (BreuilKisin.psh x.toRingHom W) (Y.map (mx x).R)) ∧
  (Function.Surjective x → Nontrivial A' → Per d ε → GrX γ X → ∀ W' Y',
    IsGradedFontaineLaffaille h d (fun a => (mx x).R (ε a)) gr γ (GeneralLinearGroup.map x.toRingHom X) μ W' Y' →
    ∃ W Y, IsGradedFontaineLaffaille h d ε gr γ X μ W Y ∧ BreuilKisin.psh x.toRingHom W = W' ∧ Y.map (mx x).R = Y')
attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂
def GradedPowerSeriesFamily : Prop := ∀ (f N h : ℕ) [NeZero f] (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (d : Γ p → ZMod f)
  (ε : ZMod f → AinfWithCoefficients p (OE E)) (gr γ : Fin N → ZMod f) (X₀ : GL (Fin N) (OE E)) μ W₀ Y₀, h + 2 ≤ p →
  IsGradedFontaineLaffaille h d ε gr γ X₀ μ W₀ Y₀ → ∃ 𝒲 : Γ p → GL (Fin N) (FontaineLaffailleLifts.MatrixPowerSeriesRing E N).R, BreuilKisin.Hom ⊤ 𝒲 ∧ GrW d gr 𝒲 ∧
    (∀ M : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ i j,
      ((𝒲 g).val - 1) i j ∈ maximalIdeal (FontaineLaffailleLifts.MatrixPowerSeriesRing E N).R ^ M) ∧
    (∀ g i j, (𝒲 g).val i j - BreuilKisin.PointClosedness.oR (FontaineLaffailleLifts.MatrixPowerSeriesRing E N) ((W₀ g).val i j) ∈ maximalIdeal (FontaineLaffailleLifts.MatrixPowerSeriesRing E N).R) ∧
    ∀ (E' : PadicCoeffField p) (le : E ≤ E') (w : (FontaineLaffailleLifts.MatrixPowerSeriesRing E N).R →ₐ[ℤ_[p]] OE E'), FiniteDimensional ℚ_[p] E' →
      (∀ a, w (BreuilKisin.PointClosedness.oR (FontaineLaffailleLifts.MatrixPowerSeriesRing E N) a) = inc le a) → (∀ s ∈ maximalIdeal (FontaineLaffailleLifts.MatrixPowerSeriesRing E N).R, w s ∈ maximalIdeal (OE E')) →
      ∃ (X : GL (Fin N) (OE E')) (ρs : Γ p → GL (Fin N) (OE E')) (Ys : _) (e : GL (Fin N) (OE E')),
        (∀ i j, X.val i j = inc le (X₀.val i j) + if γ i = γ j + 1 then w (MvPowerSeries.X (i, j)) else 0) ∧
        IsFontaineLaffaille (p := p) h X μ ρs Ys ∧ BreuilKisin.psh (rd E').toRingHom ρs = BreuilKisin.psh (rd E').toRingHom (BreuilKisin.psh (inc le).toRingHom W₀) ∧
        Ys.map (mx (rd E')).R = (Y₀.map (mx (inc le)).R).map (mx (rd E')).R ∧ One e ∧
        ∀ g, BreuilKisin.psh w.toRingHom 𝒲 g = e * ρs g * e⁻¹
end TotallyRealModularity.FontaineLaffaille
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations PadicHodge.Z BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.e
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A']
  [Algebra ℤ_[p] A'] {N h : ℕ}
theorem per_map (x : A →ₐ[ℤ_[p]] A') {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} (H : Per d ε) :
    Per d fun a => (mx x).R (ε a) :=
  ⟨H.add, H.idem.map (mx x).R, fun a => by rw [← H.phi a, mx_R_comm_frobenius], fun g a => by rw [← H.gal g a, mx_R_comm_galois]⟩
end TotallyRealModularity.FontaineLaffaille.e
end
end
section
open Polynomial Finset
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.e
section
variable {R : Type} [CommRing R] {n : ℕ}
def Eigenprojector (n : ℕ) (c t w : R) : R := c * ∑ k ∈ range n, (w ^ (n - 1) * t) ^ k
theorem s_geom {s : R} (hs : s ^ n = 1) : s * ∑ k ∈ range n, s ^ k = ∑ k ∈ range n, s ^ k := by
  have := geom_sum_mul s n
  rw [hs, sub_self] at this
  linear_combination this
theorem w_inv {w : R} (hn : 0 < n) (hw : w ^ n = 1) : w * w ^ (n - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel hn, hw]
theorem pow_act {s v y : R} (h : s * y = v * y) (k : ℕ) : s ^ k * y = v ^ k * y := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc s ^ (k + 1) * y = s ^ k * (s * y) := by ring
      _ = v * (s ^ k * y) := by rw [h]; ring
      _ = v ^ (k + 1) * y := by rw [ih]; ring
variable {c t w w' y v : R}
theorem mul_eigenprojector (hn : 0 < n) (ht : t ^ n = 1) (hw : w ^ n = 1) : t * Eigenprojector n c t w = w * Eigenprojector n c t w := by
  have hs : (w ^ (n - 1) * t) ^ n = 1 := by
    rw [mul_pow, ht, mul_one, ← pow_mul, mul_comm, pow_mul, hw, one_pow]
  have := s_geom hs
  have e : w * (w ^ (n - 1) * t) = t := by rw [← mul_assoc, w_inv hn hw, one_mul]
  simp only [Eigenprojector]
  generalize ∑ k ∈ range n, (w ^ (n - 1) * t) ^ k = S at this ⊢
  linear_combination (w * c) * this - (c * S) * e
theorem eigenprojector_mul (h : t * y = v * y) : Eigenprojector n c t w * y = c * (∑ k ∈ range n, (w ^ (n - 1) * v) ^ k) * y := by
  have h' : (w ^ (n - 1) * t) * y = (w ^ (n - 1) * v) * y := by rw [mul_assoc, h, mul_assoc]
  simp only [Eigenprojector, mul_assoc, sum_mul]
  congr 1
  exact sum_congr rfl fun k _ => pow_act h' k
theorem eigenprojector_idempotent (hn : 0 < n) (hc : c * n = 1) (ht : t ^ n = 1) (hw : w ^ n = 1) :
    Eigenprojector n c t w * Eigenprojector n c t w = Eigenprojector n c t w := by
  rw [eigenprojector_mul (mul_eigenprojector hn ht hw), mul_comm _ w, w_inv hn hw]
  simp [hc]
theorem Pj_mul_Pj_eq_zero (hn : 0 < n) (ht : t ^ n = 1) (hw' : w' ^ n = 1) (h0 : ∑ k ∈ range n, (w ^ (n - 1) * w') ^ k = 0) :
    Eigenprojector n c t w * Eigenprojector n c t w' = 0 := by
  rw [eigenprojector_mul (mul_eigenprojector hn ht hw'), h0]; simp
theorem sum_Pj_eq_one {ω : R} (hn : 0 < n) (hc : c * n = 1)
    (h0 : ∀ k, 0 < k → k < n → ∑ i ∈ range n, (ω ^ ((n - 1) * k)) ^ i = 0) :
    ∑ i ∈ range n, Eigenprojector n c t (ω ^ i) = 1 := by
  simp only [Eigenprojector, ← mul_sum]
  rw [sum_comm]
  simp only [mul_pow, ← sum_mul]
  have : ∀ k ∈ range n, (∑ i ∈ range n, ((ω ^ i) ^ (n - 1)) ^ k) * t ^ k = if k = 0 then (n : R) else 0 := by
    intro k hk
    split_ifs with e
    · simp [e]
    · have := h0 k (Nat.pos_of_ne_zero e) (mem_range.1 hk)
      rw [show ∑ i ∈ range n, ((ω ^ i) ^ (n - 1)) ^ k = ∑ i ∈ range n, (ω ^ ((n - 1) * k)) ^ i from
        sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring, this, zero_mul]
  rw [sum_congr rfl this, sum_ite_eq' (range n) 0, if_pos (mem_range.2 hn), hc]
theorem gs {s : R} {P m : ℕ} (hn : 0 < n) (hc : c * n = 1) (hs : s ^ n = 1) (hP : (P * m) % n = 1 % n) :
    ∑ k ∈ range n, (s ^ P) ^ k = ∑ k ∈ range n, s ^ k := by
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ k ∈ range n, s ^ k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ k ∈ range n, (s ^ P) ^ k := ⟨_, rfl⟩
  have u1 : (s ^ P) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hs, one_pow]
  have sa : s * a = 1 * a := by rw [one_mul, ha]; exact s_geom hs
  have ub : s ^ P * b = 1 * b := by rw [one_mul, hb]; exact s_geom u1
  have sb : s * b = 1 * b := by
    have := pow_act ub m
    rwa [← pow_mul, pow_eq_pow_mod _ hs, hP, ← pow_eq_pow_mod _ hs, pow_one, one_pow] at this
  have e1 : a * b = n * b := by
    rw [ha, sum_mul, sum_congr rfl fun k _ => pow_act sb k]; simp
  have e2 : b * a = n * a := by
    have ua : s ^ P * a = 1 * a := by simpa using pow_act sa P
    rw [hb, sum_mul, sum_congr rfl fun k _ => pow_act ua k]; simp
  have : (n : R) * a = n * b := by rw [← e1, ← e2, mul_comm]
  rw [← ha, ← hb]
  calc b = c * n * b := by rw [hc, one_mul]
    _ = c * (n * a) := by rw [this]; ring
    _ = a := by rw [← mul_assoc, hc, one_mul]
theorem map_eigenprojector (T : R →+* R) {P m : ℕ} (hn : 0 < n) (hc : c * n = 1) (ht : t ^ n = 1) (hw' : w' ^ n = 1)
    (hP : (P * m) % n = 1 % n) (hT : T t = t ^ P) (hT' : T (w' ^ P) = w' ^ P) :
    T (Eigenprojector n c t (w' ^ P)) = Eigenprojector n c t w' := by
  have tc : T c = c := by
    have : T c * n = 1 := by simpa using congrArg T hc
    calc T c = T c * (c * n) := by rw [hc, mul_one]
      _ = c * (T c * n) := by ring
      _ = c := by rw [this, mul_one]
  have hs : (w' ^ (n - 1) * t) ^ n = 1 := by
    rw [mul_pow, ht, mul_one, ← pow_mul, mul_comm, pow_mul, hw', one_pow]
  simp only [Eigenprojector, map_mul, map_sum, map_pow, tc]
  simp only [← map_pow, hT', hT]
  simp only [← pow_mul]
  rw [← gs hn hc hs hP]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_pow, ← pow_mul]
  congr 2
  ring_nf
theorem eval_act {S : Type} [CommRing S] (ι : S →+* R) (F : S[X]) (h : t * y = v * y) :
    F.eval₂ ι t * y = F.eval₂ ι v * y := by
  simp only [eval₂_eq_sum_range, sum_mul, mul_assoc, pow_act h]
end
theorem unit_or {S A : Type} [CommRing S] [CommRing A] [IsDomain A] (ι : S →+* A) {F G : S[X]} {n : ℕ} {c x : A}
    (hn : 0 < n) (h : F * G = X ^ n - 1) (hc : c * n = 1) (hx : x ^ n = 1) :
    F.eval₂ ι x = 0 ∨ IsUnit (F.eval₂ ι x) := by
  by_cases e : F.eval₂ ι x = 0
  · exact .inl e
  refine .inr ?_
  have h1 := congrArg (eval₂ ι x) h
  simp only [eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hx, sub_self, mul_eq_zero, e, false_or] at h1
  have h2 := congrArg (eval₂ ι x) (congrArg derivative h)
  simp only [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, eval₂_add, eval₂_mul, h1, mul_zero,
    zero_add, eval₂_mul, eval₂_pow, eval₂_X, sub_zero, eval₂_C] at h2
  refine IsUnit.of_mul_eq_one (eval₂ ι x (derivative G) * c * x) ?_
  simp only [map_natCast] at h2
  have : x ^ (n - 1) * x = 1 := by rw [← pow_succ, Nat.sub_add_cancel hn, hx]
  calc _ = (eval₂ ι x F * eval₂ ι x (derivative G)) * c * x := by ring
    _ = (n * x ^ (n - 1)) * c * x := by rw [h2]
    _ = (c * n) * (x ^ (n - 1) * x) := by ring
    _ = 1 := by rw [hc, this, one_mul]
theorem pow_pow_eq_of_natCast_eq {M : Type} [Monoid M] {p f : ℕ} {u : M} (hu : u ^ p ^ f = u) {x y : ℕ}
    (e : (x : ZMod f) = y) : u ^ p ^ x = u ^ p ^ y := by
  have key : ∀ x k, u ^ p ^ (x + f * k) = u ^ p ^ x := fun x k => by
    induction k with
    | zero => simp
    | succ k ih => rw [show x + f * (k + 1) = (x + f * k) + f by ring, pow_add, mul_comm, pow_mul, hu, ih]
  rcases le_total x y with h | h
  · obtain ⟨k, hk⟩ := (CharP.cast_eq_zero_iff (ZMod f) f (y - x)).1 (by
      rw [Nat.cast_sub h, sub_eq_zero]; exact e.symm)
    rw [show y = x + f * k by omega, key]
  · obtain ⟨k, hk⟩ := (CharP.cast_eq_zero_iff (ZMod f) f (x - y)).1 (by
      rw [Nat.cast_sub h, sub_eq_zero]; exact e)
    rw [show x = y + f * k by omega, key]
end TotallyRealModularity.FontaineLaffaille.e
end
end
section
open Polynomial Finset PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.e
variable {p : ℕ} [Fact p.Prime]
theorem unit_n {f n : ℕ} (hf : 0 < f) (hq : n + 1 = p ^ f) : ∃ c : ℤ_[p], c * n = 1 := by
  by_contra hc
  have h1 : (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := fun h => hc (by
    obtain ⟨u, hu⟩ := h
    exact ⟨u⁻¹.val, by rw [← hu]; simp⟩)
  have h2 : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).2 PadicInt.prime_p.not_isUnit
  have h3 : (1 : ℤ_[p]) = (p : ℤ_[p]) ^ f - n := by
    have := congrArg (Nat.cast (R := ℤ_[p])) hq
    push_cast at this
    linear_combination this
  refine (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top ?_
  rw [h3]
  exact sub_mem (Ideal.pow_mem_of_mem _ h2 _ hf) h1
theorem gz {A : Type} [CommRing A] [IsDomain A] {n : ℕ} {x : A} (h : x ^ n = 1) (h1 : x ≠ 1) :
    ∑ k ∈ range n, x ^ k = 0 := by
  have := geom_sum_mul x n
  rw [h, sub_self] at this
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
variable {f : ℕ} [NeZero f] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem ev0 {z : Fl p} {F : ℤ_[p][X]} (hF : aeval (tm z) F = 0) :
    F.eval₂ ((aR p A).comp (algebraMap ℤ_[p] A)) (iR p A (tm z)) = 0 := by
  have h : ∑ i ∈ range (F.natDegree + 1), algebraMap ℤ_[p] (Ainf p) (F.coeff i) * tm z ^ i = 0 := by
    rw [← eval₂_eq_sum_range]; exact hF
  have := congrArg (iR p A) h
  rw [map_sum, map_zero] at this
  rw [eval₂_eq_sum_range, ← this]
  exact sum_congr rfl fun i _ => by rw [map_mul, map_pow, RingHom.comp_apply, aR_alg]
def GradingIdempotent (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] (f n : ℕ) [NeZero f] (c ω : A) (t : AinfWithCoefficients p A)
    (a : ZMod f) : AinfWithCoefficients p A := Eigenprojector n (aR p A c) t (aR p A (ω ^ p ^ (-a).val))
def vv (f n p : ℕ) [NeZero f] (a : ZMod f) : ℕ := p ^ (-a).val % n
theorem frobeniusExponent_injective {n : ℕ} (hq : n + 1 = p ^ f) : Function.Injective (vv f n p) := fun a b e => by
  have hp := (Fact.out : p.Prime)
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  by_cases f1 : f = 1
  · subst f1; exact Subsingleton.elim _ _
  have lt : ∀ x, x < f → p ^ x < n := fun x hx => by
    have h2 : 2 ≤ p ^ (f - 1) := (hp.two_le.trans (Nat.le_self_pow (by omega) p))
    have h3 : p ^ (f - 1) * 2 ≤ p ^ f := by
      calc p ^ (f - 1) * 2 ≤ p ^ (f - 1) * p := Nat.mul_le_mul_left _ hp.two_le
        _ = p ^ f := by rw [← pow_succ]; congr 1; omega
    have h4 : p ^ x ≤ p ^ (f - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  simp only [vv] at e
  rw [Nat.mod_eq_of_lt (lt _ (ZMod.val_lt _)), Nat.mod_eq_of_lt (lt _ (ZMod.val_lt _))] at e
  exact neg_injective (ZMod.val_injective f (Nat.pow_right_injective hp.two_le e))
omit [Fact p.Prime] [NeZero f] [Algebra ℤ_[p] A] in
theorem pow_prime_pow_eq_self_of_pow_eq_one {n : ℕ} (hq : n + 1 = p ^ f) {ω : A} (hω : ω ^ n = 1) : ω ^ p ^ f = ω := by
  rw [← hq, pow_succ, hω, one_mul]
theorem map_Ee_eq_Ee_add {n : ℕ} (hq : n + 1 = p ^ f) (n0 : 0 < n) {c ω : A} {t : AinfWithCoefficients p A} (hcA : c * n = 1) (ht : t ^ n = 1)
    (hω : ω ^ n = 1) (T : AinfWithCoefficients p A →+* AinfWithCoefficients p A) (e : ℕ) (h1 : ∀ x, T (aR p A x) = aR p A x) (h2 : T t = t ^ p ^ e)
    (a : ZMod f) : T (GradingIdempotent p f n c ω t a) = GradingIdempotent p f n c ω t (a + e) := by
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have hcR : aR p A c * n = 1 := by simpa using congrArg (aR p A) hcA
  have : aR p A (ω ^ p ^ (-a).val) = aR p A (ω ^ p ^ (-(a + e)).val) ^ p ^ e := by
    rw [← map_pow]; congr 1; rw [← pow_mul, ← pow_add]
    exact pow_pow_eq_of_natCast_eq (pow_prime_pow_eq_self_of_pow_eq_one hq hω) (by simp)
  simp only [GradingIdempotent]
  rw [this]
  refine map_eigenprojector T (m := p ^ ((f - 1) * e)) n0 hcR ht ?_ ?_ h2 ?_
  · rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hω, one_pow, map_one]
  · have : (n + 1) ^ e ≡ 1 [MOD n] := by simpa using (show n + 1 ≡ 1 [MOD n] by simp [Nat.ModEq]).pow e
    rw [hq, ← pow_mul] at this
    rw [← pow_add, show e + (f - 1) * e = f * e by
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      simp; ring]
    exact this
  · rw [← map_pow, h1]
variable [IsDomain A]
theorem Ee_mul_Ee_eq_zero_of_ne {n : ℕ} (hq : n + 1 = p ^ f) (n0 : 0 < n) {c ω : A} {t : AinfWithCoefficients p A} (ht : t ^ n = 1)
    (hω : IsPrimitiveRoot ω n) {a b : ZMod f} (hab : a ≠ b) : GradingIdempotent p f n c ω t a * GradingIdempotent p f n c ω t b = 0 := by
  have wn : ∀ a : ZMod f, (ω ^ p ^ (-a).val) ^ n = 1 := fun a => by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  refine Pj_mul_Pj_eq_zero n0 ht (by rw [← map_pow, wn, map_one]) ?_
  have : (ω ^ p ^ (-a).val) ^ (n - 1) * ω ^ p ^ (-b).val ≠ 1 := fun e => hab (frobeniusExponent_injective hq (by
    have e2 := congrArg (ω ^ p ^ (-a).val * ·) e
    simp only [← mul_assoc, w_inv n0 (wn a), one_mul, mul_one] at e2
    rw [pow_eq_pow_mod _ hω.pow_eq_one, pow_eq_pow_mod (p ^ (-a).val) hω.pow_eq_one] at e2
    exact (hω.pow_inj (Nat.mod_lt _ n0) (Nat.mod_lt _ n0) e2).symm))
  have e0 := gz (n := n) (by rw [mul_pow, ← pow_mul, mul_comm (n - 1), pow_mul, wn, wn]; simp) this
  simpa using congrArg (aR p A) e0
theorem Pj_eq_zero_of_aeval_ne_zero {n i : ℕ} (n0 : 0 < n) {c ω : A} {z : Fl p} {F G : ℤ_[p][X]} (hcA : c * n = 1) (hz : z ^ n = 1)
    (hω : ω ^ n = 1) (hFG : F * G = X ^ n - 1) (hF : aeval (tm z) F = 0) (nr : aeval (ω ^ i) F ≠ 0) :
    Eigenprojector n (aR p A c) (iR p A (tm z)) (aR p A ω ^ i) = 0 := by
  have ht : iR p A (tm z) ^ n = 1 := by rw [← map_pow, ← tiltTeichmuller_pow, hz]; simp
  have xn : (ω ^ i) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have un := (unit_or (algebraMap ℤ_[p] A) n0 hFG hcA xn).resolve_left nr
  have act := mul_eigenprojector (c := aR p A c) n0 ht (w := aR p A ω ^ i) (by rw [← map_pow, ← map_pow, xn, map_one])
  have e := eval_act ((aR p A).comp (algebraMap ℤ_[p] A)) F act
  rw [ev0 hF, zero_mul, show F.eval₂ ((aR p A).comp (algebraMap ℤ_[p] A)) (aR p A ω ^ i) =
    aR p A (F.eval₂ (algebraMap ℤ_[p] A) (ω ^ i)) by rw [← map_pow, ← hom_eval₂]] at e
  exact (un.map (aR p A)).mul_right_eq_zero.1 e.symm
theorem sum_gradingIdempotent {n : ℕ} (hq : n + 1 = p ^ f) (n0 : 0 < n) {c ω : A} {z : Fl p} {F G : ℤ_[p][X]} (hcA : c * n = 1)
    (hz : z ^ n = 1) (hω : IsPrimitiveRoot ω n) (hFG : F * G = X ^ n - 1) (hF : aeval (tm z) F = 0)
    (hr : ∀ i, aeval (ω ^ i) F = 0 → ∃ e, ω ^ i = ω ^ p ^ e) : ∑ a, GradingIdempotent p f n c ω (iR p A (tm z)) a = 1 := by
  have hcR : aR p A c * n = 1 := by simpa using congrArg (aR p A) hcA
  have h0 : ∀ k, 0 < k → k < n → ∑ i ∈ range n, (aR p A ω ^ ((n - 1) * k)) ^ i = 0 := fun k k0 kn => by
    have x1 : ω ^ ((n - 1) * k) ≠ 1 := fun e => by
      have : ω ^ k = 1 := by
        have h := congrArg (· ^ k) hω.pow_eq_one
        simp only [one_pow, ← pow_mul] at h
        rwa [show n * k = (n - 1) * k + k by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp; ring, pow_add, e, one_mul] at h
      exact absurd (hω.dvd_of_pow_eq_one k this) (Nat.not_dvd_of_pos_of_lt k0 kn)
    have e0 := gz (n := n) (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) x1
    simpa using congrArg (aR p A) e0
  have tot := sum_Pj_eq_one (t := iR p A (tm z)) (ω := aR p A ω) n0 hcR h0
  have this : ∀ a : ZMod f, GradingIdempotent p f n c ω (iR p A (tm z)) a = Eigenprojector n (aR p A c) (iR p A (tm z)) (aR p A ω ^ vv f n p a) :=
    fun a => by rw [GradingIdempotent, vv, ← map_pow, ← pow_eq_pow_mod _ hω.pow_eq_one]
  simp only [this]
  rw [← tot, ← sum_image (s := univ) (g := vv f n p)
    (f := fun i => Eigenprojector n (aR p A c) (iR p A (tm z)) (aR p A ω ^ i)) (frobeniusExponent_injective hq).injOn]
  refine sum_subset (fun i hi => ?_) fun i hi hni => ?_
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hi; exact mem_range.2 (Nat.mod_lt _ n0)
  refine Pj_eq_zero_of_aeval_ne_zero n0 hcA hz hω.pow_eq_one hFG hF fun e0 => hni ?_
  obtain ⟨e, he⟩ := hr i e0
  refine mem_image.2 ⟨-(e : ZMod f), mem_univ _, ?_⟩
  have : ω ^ vv f n p (-(e : ZMod f)) = ω ^ i := by
    rw [vv, ← pow_eq_pow_mod _ hω.pow_eq_one, he]; exact pow_pow_eq_of_natCast_eq (pow_prime_pow_eq_self_of_pow_eq_one hq hω.pow_eq_one) (by simp)
  exact hω.pow_inj (Nat.mod_lt _ n0) (mem_range.1 hi) this
theorem per_of {n : ℕ} (hq : n + 1 = p ^ f) (n0 : 0 < n) {d : Γ p → ZMod f} (hadd : ∀ a b, d (a * b) = d a + d b) {ω : A}
    {z : Fl p} {F G : ℤ_[p][X]} (hω : IsPrimitiveRoot ω n) (hz : z ^ n = 1) (hσ : ∀ g, σF g z = z ^ p ^ (d g).val)
    (hFG : F * G = X ^ n - 1) (hF : aeval (tm z) F = 0) (hr : ∀ i, aeval (ω ^ i) F = 0 → ∃ e, ω ^ i = ω ^ p ^ e) :
    ∃ ε : ZMod f → AinfWithCoefficients p A, Per d ε := by
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  obtain ⟨c₀, hc₀⟩ := unit_n (p := p) hf hq
  obtain ⟨c, hc⟩ : ∃ c : A, c = algebraMap ℤ_[p] A c₀ := ⟨_, rfl⟩
  have hcA : c * n = 1 := by simpa [hc] using congrArg (algebraMap ℤ_[p] A) hc₀
  have hcR : aR p A c * n = 1 := by simpa using congrArg (aR p A) hcA
  have ht : iR p A (tm z) ^ n = 1 := by rw [← map_pow, ← tiltTeichmuller_pow, hz]; simp
  have hw' : ∀ a : ZMod f, aR p A (ω ^ p ^ (-a).val) ^ n = 1 := fun a => by
    rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, map_one]
  refine ⟨GradingIdempotent p f n c ω (iR p A (tm z)), hadd, ⟨⟨fun a => ?_, fun a b hab => ?_⟩, ?_⟩, fun a => ?_, fun g a => ?_⟩
  · exact eigenprojector_idempotent n0 hcR ht (hw' a)
  · exact Ee_mul_Ee_eq_zero_of_ne hq n0 ht hω hab
  · exact sum_gradingIdempotent hq n0 hcA hz hω hFG hF hr
  · have := map_Ee_eq_Ee_add hq n0 hcA ht hω.pow_eq_one (mφ p A).R 1 (fun x => fR_a x) (by
      rw [pow_one, ← map_pow, ← tiltTeichmuller_pow, ← frobenius_teichmuller_ainf₂]; exact fR_i _) a
    simpa using this
  · have := map_Ee_eq_Ee_add hq n0 hcA ht hω.pow_eq_one (mσ A g).R (d g).val (fun x => galois_coeffInclusion g x) (by
      rw [← map_pow, ← tiltTeichmuller_pow, ← hσ, ← galois_teichmuller_ainf]; exact galois_ainfInclusion g _) a
    simpa using this
end TotallyRealModularity.FontaineLaffaille.e
end
end
section
open Polynomial Finset PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.e
variable {p : ℕ} [Fact p.Prime]
theorem fix_nat {R : Type} [CommRing R] [IsDomain R] [CharP R p] {c : R} (h : c ^ p = c) : ∃ a : ℕ, c = a := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨S, hS⟩ : ∃ S : Finset R, S = (range p).image (Nat.cast : ℕ → R) := ⟨_, rfl⟩
  have nd : (X ^ p - X : R[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp.one_lt)]; simp
  have ne : (X ^ p - X : R[X]) ≠ 0 := fun e => by
    rw [e, natDegree_zero] at nd
    exact hp.ne_zero nd.symm
  have card : S.card = p := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    exact fun a ha b hb e => by
      have := (CharP.natCast_eq_natCast R p).1 e
      exact Nat.ModEq.eq_of_lt_of_lt this (by simpa using ha) (by simpa using hb)
  have root : ∀ x ∈ S, x ^ p = x := fun x hx => by
    rw [hS] at hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    calc (a : R) ^ p = ZMod.castHom (dvd_refl p) R ((a : ZMod p) ^ p) := by simp only [map_pow, map_natCast]
      _ = a := by rw [ZMod.pow_card, map_natCast]
  have mem : c ∈ S := by
    by_contra hc
    have h1 : insert c S ⊆ (X ^ p - X : R[X]).roots.toFinset := fun x hx => by
      rw [Multiset.mem_toFinset, mem_roots ne, IsRoot.def]
      have : x ^ p = x := by
        rcases mem_insert.1 hx with rfl | hx
        · exact h
        · exact root x hx
      simp [this]
    have h2 := (Finset.card_le_card h1).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    rw [card_insert_of_notMem hc, card, nd] at h2
    omega
  rw [hS] at mem
  obtain ⟨a, -, rfl⟩ := mem_image.1 mem
  exact ⟨a, rfl⟩
theorem fix_F {c : Fl p} (h : c ^ p = c) (g : Γ p) : σF g c = c := by
  obtain ⟨a, rfl⟩ := fix_nat h
  exact map_natCast _ _
theorem frob_pow {n : ℕ} (n0 : 0 < n) {z : Fl p} (hz : z ^ p ^ n = z) (g : Γ p) : ∃ e, σF g z = z ^ p ^ e := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fl p), T = (range n).image fun e => z ^ p ^ e := ⟨_, rfl⟩
  have inj : Function.Injective (frobenius (Fl p) p) := frobenius_inj _ _
  have sub : T.image (frobenius (Fl p) p) ⊆ T := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [hT] at hy ⊢
    obtain ⟨e, he, rfl⟩ := mem_image.1 hy
    rw [frobenius_def, ← pow_mul, ← pow_succ]
    rcases (Nat.succ_le_of_lt (mem_range.1 he)).eq_or_lt with e1 | e1
    · exact mem_image.2 ⟨0, mem_range.2 n0, by simp only [Nat.succ_eq_add_one] at e1; rw [e1, hz]; simp⟩
    · exact mem_image.2 ⟨e + 1, mem_range.2 e1, rfl⟩
  have eqT : T.image (frobenius (Fl p) p) = T :=
    Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injective _ inj])
  obtain ⟨P, hP⟩ : ∃ P : (Fl p)[X], P = ∏ r ∈ T, (X - C r) := ⟨_, rfl⟩
  have pf : P.map (frobenius (Fl p) p) = P := by
    rw [hP, Polynomial.map_prod]
    conv_rhs => rw [← eqT, Finset.prod_image inj.injOn]
    simp
  have pg : P.map (σF g) = P := by
    ext i
    rw [coeff_map]
    refine fix_F ?_ g
    have := congrArg (fun Q => Q.coeff i) pf
    simpa [coeff_map, frobenius_def] using this
  have z0 : P.eval z = 0 := by
    rw [hP, eval_prod]
    refine prod_eq_zero (i := z) (by rw [hT]; exact mem_image.2 ⟨0, mem_range.2 n0, by simp⟩) (by rw [eval_sub, eval_X, eval_C, sub_self])
  have z1 : P.eval (σF g z) = 0 := by
    conv_lhs => rw [← pg]
    rw [eval_map, eval₂_at_apply, z0, map_zero]
  rw [hP, eval_prod, prod_eq_zero_iff] at z1
  obtain ⟨r, hr, e⟩ := z1
  rw [hT] at hr
  obtain ⟨i, -, rfl⟩ := mem_image.1 hr
  exact ⟨i, by simpa [sub_eq_zero] using e⟩
def cZ : Qp p →ₐ[ℤ_[p]] ℂ_[p] :=
  ⟨(PadicHodge.G.cA : Qp p →ₐ[ℚ_[p]] ℂ_[p]).toRingHom, fun a => (PadicHodge.G.cA : Qp p →ₐ[ℚ_[p]] ℂ_[p]).commutes a⟩
theorem core {N : ℕ} (N0 : 0 < N) {z : Fl p} (hz : IsPrimitiveRoot z N) (hb : IsFrobeniusPeriodic z) :
    ∃ (ω : Qp p) (F G : ℤ_[p][X]), IsPrimitiveRoot ω N ∧ F * G = X ^ N - 1 ∧ aeval (tm z) F = 0 ∧
      (∀ g e, σF g z = z ^ e ↔ g ω = ω ^ e) ∧ (∀ y : Qp p, aeval y F = 0 → ∃ g : Γ p, g ω = y) ∧
      ∀ a, aeval (tm (z ^ a)) F = 0 → aeval (ω ^ a) F = 0 := by
  obtain ⟨ω, hω⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (z.untilt : ℂ_[p])) (IsIntegral.of_pow N0 (by
    rw [← SubmonoidClass.coe_pow, ← map_pow, hz.pow_eq_one, map_one]; exact isIntegral_one))
  have ωp : ∀ i, ((ω ^ i : Qp p) : ℂ_[p]) = (z ^ i).untilt := fun i => by
    rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, hω, map_pow]; rfl
  have fb : ∀ i, IsFrobeniusPeriodic (z ^ i) := fun i => by
    obtain ⟨n, h1, h2⟩ := hb; exact ⟨n, h1, by rw [← pow_mul, mul_comm, pow_mul, h2]⟩
  have inj : ∀ i j, ω ^ i = ω ^ j ↔ z ^ i = z ^ j := fun i j =>
    ⟨fun h => IsFrobeniusPeriodic.eq (fb i) (fb j) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rw [← ωp, ← ωp, h]; simp)),
      fun h => coe_inj (by rw [ωp, ωp, h])⟩
  have pω : IsPrimitiveRoot ω N := ⟨by simpa [hz.pow_eq_one] using (inj N 0).2,
    fun l hl => hz.dvd_of_pow_eq_one l (by simpa [hl] using (inj l 0).1)⟩
  have hI : IsIntegral ℤ_[p] ω := IsIntegral.of_pow N0 (by rw [pω.pow_eq_one]; exact isIntegral_one)
  obtain ⟨G, hG⟩ := minpoly.isIntegrallyClosed_dvd hI (p := X ^ N - 1) (by simp [pω.pow_eq_one])
  have : IsDomain (Ainf p) := inferInstanceAs (IsDomain (WittVector p (Fl p)))
  have : IsGalois ℚ_[p] (Qp p) := IsAlgClosure.isGalois _ _
  let th : Ainf p →ₐ[ℤ_[p]] ℂ_[p] := ⟨(𝓞_ℂ_[p]).subtype.comp (θ p), θ_alg⟩
  have tr : ∀ (P : ℤ_[p][X]) a, th (aeval (tm (z ^ a)) P) = ((aeval (ω ^ a) P : Qp p) : ℂ_[p]) := fun P a => by
    rw [← aeval_algHom_apply]
    have : th (tm (z ^ a)) = ((ω ^ a : Qp p) : ℂ_[p]) := by rw [ωp]; exact congrArg (fun x : PadicComplexIntegers₃ p => (x : ℂ_[p])) (theta_teichmuller_eq_untilt₂ (z ^ a))
    have e : ((ω ^ a : Qp p) : ℂ_[p]) = cZ (ω ^ a) := rfl
    rw [this, e, aeval_algHom_apply]; rfl
  have G0 : aeval (tm z) G ≠ 0 := fun e => by
    have h1 := tr G 1
    simp only [pow_one] at h1
    rw [e, map_zero] at h1
    have e1 : aeval ω G = 0 := coe_inj (by simpa using h1.symm)
    have h2 := congrArg (aeval ω) (congrArg derivative hG)
    simp only [derivative_mul, map_add, map_mul, minpoly.aeval, e1, mul_zero, zero_mul, add_zero] at h2
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_mul, map_natCast, map_pow, aeval_X] at h2
    simp at h2
    rcases h2 with h | h
    · omega
    · exact pω.ne_zero N0.ne' h.1
  have F1 : aeval (tm z) (minpoly ℤ_[p] ω) = 0 := by
    have h1 := congrArg (aeval (tm z)) hG
    rw [map_mul, map_sub, map_pow, aeval_X, ← tiltTeichmuller_pow, hz.pow_eq_one, map_one, show tm (1 : Fl p) = 1 from map_one _, sub_self] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right G0
  have gc : ∀ g : Γ p, ((g ω : Qp p) : ℂ_[p]) = ((σF g z).untilt : ℂ_[p]) := fun g => by
    rw [untilt_σF, ← σC_coe, hω]; rfl
  refine ⟨ω, minpoly ℤ_[p] ω, G, pω, hG.symm, F1, fun g e => ⟨fun h => coe_inj (by rw [gc, h, ωp]), fun h =>
    IsFrobeniusPeriodic.eq (hb.σ g) (fb e) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rw [← gc, ← ωp, h]; simp))⟩, fun y hy => ?_, fun a e => ?_⟩
  · have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hI
    have hJ : IsIntegral ℚ_[p] ω := hI.tower_top
    have c : IsConjRoot ℚ_[p] ω y := isConjRoot_of_aeval_eq_zero hJ (by rw [e1, aeval_map_algebraMap]; exact hy)
    obtain ⟨s, hs⟩ := isConjRoot_iff_exists_algEquiv.1 c.symm
    exact ⟨s, hs⟩
  · have h1 := tr (minpoly ℤ_[p] ω) a
    rw [e, map_zero] at h1
    exact coe_inj (by simpa using h1.symm)
end TotallyRealModularity.FontaineLaffaille.e
end
end
section
open Matrix PadicHodge TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.f
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {R M N : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Finite R N]
theorem tor {C B : Submodule R N} (h : C ≤ B) :
    Module.finrank R B ≤ Module.finrank R C ↔ ∀ c ∈ B, ∃ a : R, a ≠ 0 ∧ a • c ∈ C := by
  have e := (C.comap B.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at e
  have m := Submodule.finrank_mono h
  rw [show Module.finrank R B ≤ Module.finrank R C ↔ Module.finrank R (B ⧸ C.comap B.subtype) = 0 by omega,
    Module.finrank_eq_zero_iff]
  refine ⟨fun H c hc => ?_, fun H x => ?_⟩
  · obtain ⟨a, h1, h2⟩ := H (Submodule.Quotient.mk ⟨c, hc⟩)
    exact ⟨a, h1, (Submodule.Quotient.mk_eq_zero (C.comap B.subtype) (x := a • (⟨c, hc⟩ : B))).1 h2⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, h1, h2⟩ := H x x.2
    exact ⟨a, h1, (Submodule.Quotient.mk_eq_zero (C.comap B.subtype) (x := a • x)).2 h2⟩
end
variable {p : ℕ} [Fact p.Prime] {n n' h : ℕ}
theorem matrix_map_smul {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : A) (U : Matrix (Fin n) (Fin n') A) :
    (a • U).map f = f a • U.map f := Matrix.ext fun _ _ => map_mul f _ _
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def ST (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (P' : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) :
    Submodule A (Matrix (Fin n) (Fin n') A × Matrix (Fin n) (Fin n') A) where
  carrier := {x | x.1.map (BreuilKisin.aB (p := p) A) * P' = P * x.2.map (BreuilKisin.aB (p := p) A)}
  zero_mem' := by simp
  add_mem' := fun {x y} a b => by
    change _ = _ at a b ⊢
    rw [Prod.fst_add, Prod.snd_add, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), Matrix.add_mul, a, b,
      ← Matrix.mul_add]
  smul_mem' := fun a U b => by
    change _ = _ at b ⊢
    rw [Prod.smul_fst, Prod.smul_snd, matrix_map_smul, matrix_map_smul, Matrix.smul_mul, b, ← Matrix.mul_smul]
variable [Module.Finite ℤ_[p] A]
end
end TotallyRealModularity.FontaineLaffaille.f
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.m
attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂
theorem ex_seq {α : ℕ → Type} (r : ∀ N, α (N + 1) → α N → Prop) (a : α 0) (h : ∀ N a, ∃ a', r N a' a) :
    ∃ s : ∀ N, α N, s 0 = a ∧ ∀ N, r N (s (N + 1)) (s N) := by
  choose F hF using h
  exact ⟨fun N => Nat.rec a F N, rfl, fun N => hF N _⟩

theorem unit_of {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ} (U : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, M i j - U.val i j ∈ maximalIdeal R) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det]
  have : (residue R).mapMatrix M = (residue R).mapMatrix U.val := Matrix.ext fun i j => Ideal.Quotient.eq.2 (h i j)
  rw [this, ← RingHom.map_det, residue_ne_zero_iff_isUnit]
  exact (isUnit_iff_isUnit_det _).1 U.isUnit

variable {l : ℕ} [Fact l.Prime] {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
abbrev mq (N : ℕ) : (MatrixPowerSeriesRing E n).R →ₐ[ℤ_[l]] Q (MatrixPowerSeriesRing E n) N := Ideal.Quotient.mkₐ ℤ_[l] _

theorem q_ext {x y : (MatrixPowerSeriesRing E n).R} (h : ∀ N, mq N x = mq N y) : x = y := by
  have := (MatrixPowerSeriesRing E n).complete
  refine LocalLiftingRing.haus_eq (I := maximalIdeal _) fun N => ?_
  exact Ideal.pow_le_pow_right (Nat.le_succ N) (Ideal.Quotient.eq.1 (h N))

theorem lim (a : ∀ N, Q (MatrixPowerSeriesRing E n) N) (h : ∀ N, pi N (a (N + 1)) = a N) : ∃ x, ∀ N, mq N x = a N := by
  have := (MatrixPowerSeriesRing E n).complete
  choose r hr using fun N => Ideal.Quotient.mk_surjective (a N)
  have h1 : ∀ N, r N - r (N + 1) ∈ maximalIdeal _ ^ (N + 1) := fun N => Ideal.Quotient.eq.1 (by
    rw [hr, ← h N, ← hr]; rfl)
  obtain ⟨L, hL⟩ := LocalLiftingRing.prec_ex (I := maximalIdeal _) r
    (LocalLiftingRing.cauchy_of fun N => Ideal.pow_le_pow_right (Nat.le_succ N) (h1 N))
  refine ⟨L, fun N => ?_⟩
  rw [← hr]
  exact (Ideal.Quotient.eq.2 (by simpa using add_mem (h1 N) (hL (N + 1)))).symm

theorem gl_ext {k : ℕ} {x y : GL (Fin k) (MatrixPowerSeriesRing E n).R} (h : ∀ N, GeneralLinearGroup.map (mq N).toRingHom x =
    GeneralLinearGroup.map (mq N).toRingHom y) : x = y :=
  Units.ext (Matrix.ext fun i j => q_ext fun N => congrArg (fun M : GL (Fin k) (Q (MatrixPowerSeriesRing E n) N) => M.val i j) (h N))

theorem exists_GL_of_compatible {k : ℕ} (a : ∀ N, GL (Fin k) (Q (MatrixPowerSeriesRing E n) N))
    (h : ∀ N, GeneralLinearGroup.map (pi N).toRingHom (a (N + 1)) = a N) :
    ∃ x : GL (Fin k) (MatrixPowerSeriesRing E n).R, ∀ N, GeneralLinearGroup.map (mq N).toRingHom x = a N := by
  choose x hx using fun i j => lim (fun N => (a N).val i j) fun N =>
    congrArg (fun M : GL (Fin k) (Q (MatrixPowerSeriesRing E n) N) => M.val i j) (h N)
  choose y hy using fun i j => lim (fun N => (a N)⁻¹.val i j) fun N => by
    rw [← h N, ← map_inv]; rfl
  have ex : ∀ N, (Matrix.of x).map (mq N) = (a N).val := fun N => Matrix.ext fun i j => hx i j N
  have ey : ∀ N, (Matrix.of y).map (mq N) = (a N)⁻¹.val := fun N => Matrix.ext fun i j => hy i j N
  have e : Matrix.of x * Matrix.of y = 1 := Matrix.ext fun i j => q_ext fun N => by
    have : (Matrix.of x * Matrix.of y).map (mq N) = (1 : Matrix (Fin k) (Fin k) (MatrixPowerSeriesRing E n).R).map (mq N) := by
      rw [Matrix.map_mul, ex, ey, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrFun (congrFun this i) j
  exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, fun N => Units.ext (ex N)⟩

variable {E'' : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E''] {μ : Fin n → ℕ} {h : ℕ}

theorem spec_app (hh : h + 2 ≤ l) (Xs : GL (Fin n) (MatrixPowerSeriesRing E n).R) (rx : Γ l → GL (Fin n) (MatrixPowerSeriesRing E n).R)
    (Y : ∀ N, Matrix (Fin n) (Fin n) (AinfWithCoefficients l (Q (MatrixPowerSeriesRing E n) N)))
    (F : ∀ N, IsFontaineLaffaille h (GeneralLinearGroup.map (mq N).toRingHom Xs) μ (BreuilKisin.psh (mq N).toRingHom rx) (Y N))
    (Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))) (hY : ∀ N, (Y N).map (mx (p0 (E := E) (n := n) N)).R = Y0.map (mx (g0 (E := E) (n := n))).R)
    (le : E ≤ E'') (wx : (MatrixPowerSeriesRing E n).R →ₐ[ℤ_[l]] PadicHodge.OE E'') (hw : ∀ a, wx (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) a) = inc le a)
    (hm : ∀ s ∈ maximalIdeal (MatrixPowerSeriesRing E n).R, wx s ∈ maximalIdeal (PadicHodge.OE E''))
    {ρs : Γ l → GL (Fin n) (PadicHodge.OE E'')} {Ys : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E''))}
    (Fs : IsFontaineLaffaille (p := l) h (GeneralLinearGroup.map wx.toRingHom Xs) μ ρs Ys)
    (ys : Ys.map (mx (rd E'')).R = (Y0.map (mx (inc le)).R).map (mx (rd E'')).R) :
    ∃ e : GL (Fin n) (PadicHodge.OE E''), One e ∧ ∀ γ, BreuilKisin.psh wx.toRingHom rx γ = e * ρs γ * e⁻¹ := by
  obtain ⟨r, r1, hr⟩ := norm_le_unif (E := E'')
  have r0 : 0 ≤ r := (norm_nonneg _).trans (hr 0 (by simp))
  let K : ℕ → Ideal (PadicHodge.OE E'') := fun N =>
    { carrier := {o | ‖(o : Qp l)‖ ≤ r ^ N}
      add_mem' := fun {a b} ha hb => by
        change ‖((a + b : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ N
        rw [Subalgebra.coe_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      zero_mem' := by change ‖((0 : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ N; simp [pow_nonneg r0]
      smul_mem' := fun c o ho => by
        change ‖((c * o : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ N
        rw [Subalgebra.coe_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans ho }
  have hK : ∀ N, maximalIdeal (MatrixPowerSeriesRing E n).R ^ N ≤ (K N).comap wx := fun N => by
    induction N with
    | zero => intro s _; change ‖((wx s : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ 0; rw [pow_zero]; exact (wx s).2.2
    | succ N ih =>
      rw [pow_succ]
      refine Ideal.mul_le.2 fun a ha b hb => ?_
      change ‖((wx (a * b) : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ (N + 1)
      rw [map_mul, Subalgebra.coe_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih ha) (hr _ (mem_maximalIdeal_iff_norm_lt_one₂.1 (hm b hb))) (norm_nonneg _) (pow_nonneg r0 N)
  let J : ℕ → Ideal (PadicHodge.OE E'') := fun N => Ideal.map wx (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (N + 1))
  have hJ : ∀ N, ∀ a ∈ J N, ‖(a : Qp l)‖ ≤ r ^ N := fun N a ha =>
    ((Ideal.map_le_iff_le_comap.2 (hK (N + 1))) ha).trans (pow_le_pow_of_le_one r0 r1.le (by omega))
  have Jm : ∀ N, J N ≤ maximalIdeal (PadicHodge.OE E'') := fun N =>
    Ideal.map_le_iff_le_comap.2 fun s hs => hm s (Ideal.pow_le_self (by omega) hs)
  refine (spec hh Fs (BreuilKisin.psh wx.toRingHom rx) J r0 r1 hJ Jm fun N => ?_).imp
    fun e ⟨h1, h2⟩ => ⟨fun i j => mem_maximalIdeal_iff_norm_lt_one₂.2 (h1 i j), h2⟩
  let wN : Q (MatrixPowerSeriesRing E n) N →ₐ[ℤ_[l]] PadicHodge.OE E'' ⧸ J N := Ideal.quotientMapₐ (J N) wx Ideal.le_comap_map
  have F' := AinfFrobeniusEquations.IsFontaineLaffaille.map wN (F N)
  have eX : GeneralLinearGroup.map wN.toRingHom (GeneralLinearGroup.map (mq N).toRingHom Xs) =
      GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l] (J N)).toRingHom
        (GeneralLinearGroup.map wx.toRingHom Xs) := Units.ext (Matrix.ext fun _ _ => rfl)
  have eρ : BreuilKisin.psh wN.toRingHom (BreuilKisin.psh (mq N).toRingHom rx) =
      BreuilKisin.psh (Ideal.Quotient.mkₐ ℤ_[l] (J N)).toRingHom (BreuilKisin.psh wx.toRingHom rx) :=
    funext fun γ => Units.ext (Matrix.ext fun _ _ => rfl)
  rw [eX, eρ] at F'
  refine ⟨(Y N).map (mx wN).R, F', ?_⟩
  let w0 : Q (MatrixPowerSeriesRing E n) 0 →ₐ[ℤ_[l]] PadicHodge.OE E'' ⧸ maximalIdeal (PadicHodge.OE E'') :=
    Ideal.quotientMapₐ _ wx fun s hs => hm s (by simpa using hs)
  have ea : (Ideal.Quotient.factorₐ ℤ_[l] (Jm N)).comp wN = w0.comp (p0 N) :=
    Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ => rfl)
  have eb : w0.comp g0 = (rd E'').comp (inc le) :=
    AlgHom.ext fun a => by
      change Ideal.Quotient.mk _ (wx (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) a)) = _
      rw [hw]; rfl
  rw [matrix_map_map_algHom_comp] at ys
  rw [matrix_map_map_algHom_comp, ea, ← matrix_map_map_algHom_comp, hY, matrix_map_map_algHom_comp, eb]
  exact ys.symm

variable {f : ℕ} [NeZero f] {d : Γ l → ZMod f} {ε : ZMod f → AinfWithCoefficients l (OE E)} {gr γ : Fin n → ZMod f}
  {X0 : GL (Fin n) (OE E)} {W0 : Γ l → GL (Fin n) (OE E)} {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (OE E))}

theorem levels (g1 : GradedDataPushAndLift l) (hh : h + 2 ≤ l) (F0 : IsGradedFontaineLaffaille h d ε gr γ X0 μ W0 Y0) (Xs : GL (Fin n) (MatrixPowerSeriesRing E n).R)
    (gx : GrX γ Xs) (x0 : GeneralLinearGroup.map (mq 0).toRingHom Xs = GeneralLinearGroup.map (g0 (E := E) (n := n)).toRingHom X0) :
    ∃ (ρ : ∀ N, Γ l → GL (Fin n) (Q (MatrixPowerSeriesRing E n) N)) (Y : ∀ N, Matrix (Fin n) (Fin n) (AinfWithCoefficients l (Q (MatrixPowerSeriesRing E n) N))),
      (∀ N, IsFontaineLaffaille h (GeneralLinearGroup.map (mq N).toRingHom Xs) μ (ρ N) (Y N) ∧ GrW d gr (ρ N)) ∧
      ρ 0 = BreuilKisin.psh (g0 (E := E) (n := n)).toRingHom W0 ∧ (∀ N, BreuilKisin.psh (pi N).toRingHom (ρ (N + 1)) = ρ N) ∧
      ∀ N, (Y N).map (mx (p0 (E := E) (n := n) N)).R = Y0.map (mx (g0 (E := E) (n := n))).R := by
  let g : ∀ N, OE E →ₐ[ℤ_[l]] Q (MatrixPowerSeriesRing E n) N := fun N => (mq N).comp (BreuilKisin.PointClosedness.oR _)
  have G := fun N => (g1 f n h _ _ (g N) d ε gr γ X0 μ ⟨PadicHodge.W.fin_OE E, locO E⟩ hh).1 _ _ F0
  have e0 : g 0 = g0 := rfl
  obtain ⟨s, s0, hs⟩ := ex_seq (α := fun N => {q : (Γ l → GL (Fin n) (Q (MatrixPowerSeriesRing E n) N)) ×
      Matrix (Fin n) (Fin n) (AinfWithCoefficients l (Q (MatrixPowerSeriesRing E n) N)) //
      IsGradedFontaineLaffaille h d (fun a => (mx (g N)).R (ε a)) gr γ (GeneralLinearGroup.map (mq N).toRingHom Xs) μ q.1 q.2})
    (fun N q' q => BreuilKisin.psh (pi N).toRingHom q'.1.1 = q.1.1 ∧ q'.1.2.map (mx (pi N)).R = q.1.2)
    ⟨(BreuilKisin.psh (g0 (E := E) (n := n)).toRingHom W0, Y0.map (mx (g0 (E := E) (n := n))).R), by rw [x0, ← e0]; exact G 0⟩ fun N q => by
      obtain ⟨W, Y, H, e⟩ := (g1 f n h _ _ (pi N) d _ gr γ (GeneralLinearGroup.map (mq (N + 1)).toRingHom Xs) μ
        (finQ _ (N + 1)) hh).2 (Ideal.Quotient.factor_surjective
          (Ideal.pow_le_pow_right (by omega : N + 1 ≤ N + 1 + 1))) (ntQ _ N) (G (N + 1)).per
        (fun i j e => (congrArg (mq (N + 1)) (gx i j e)).trans (map_zero _)) q.1.1 q.1.2
        (by simp only [mx_R_mx_R_eq_comp]; exact q.2)
      exact ⟨⟨(W, Y), H⟩, e⟩
  refine ⟨fun N => (s N).1.1, fun N => (s N).1.2, fun N => ⟨(s N).2.fl, (s N).2.w⟩, by simp only [s0],
    fun N => (hs N).1, fun N => ?_⟩
  induction N with
  | zero => simp only [s0, p0_zero]; exact Matrix.ext fun i j => mx_id_R_apply _
  | succ N ih => beta_reduce at ih ⊢; rw [← ih, ← (hs N).2, ← p0_succ, matrix_map_map_algHom_comp]

theorem fam (p : ℕ) [Fact p.Prime] (g1 : GradedDataPushAndLift p) : GradedPowerSeriesFamily p := by
  intro f n h _ E _ d ε gr γ X0 μ W0 Y0 hh F0
  let x : Matrix (Fin n) (Fin n) (MatrixPowerSeriesRing E n).R := Matrix.of fun i j => BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) (X0.val i j) +
    if γ i = γ j + 1 then xv i j else 0
  have hx : ∀ i j, x i j - BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) (X0.val i j) ∈ maximalIdeal (MatrixPowerSeriesRing E n).R := fun i j => by
    simp only [x, Matrix.of_apply, add_sub_cancel_left]
    split_ifs
    exacts [xv_mem_maximalIdeal i j, zero_mem _]
  have u := unit_of (GeneralLinearGroup.map (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n)).toRingHom X0) x hx
  obtain ⟨ρ, Y, F, r0, rs, ys⟩ := levels g1 hh F0 u.unit
    (fun i j e => by
      change x i j = 0
      simp [x, e, F0.x i j e])
    (Units.ext (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by rw [zero_add, pow_one]; exact hx i j)))
  choose 𝒲 hW using fun g => exists_GL_of_compatible (fun N => ρ N g) fun N => congrFun (rs N) g
  have hc := fun N => (fLex p n h _ _ μ (finQ _ N) hh F0.fl.le).2.1 _ _ (F N).1
  have ent : ∀ N g i j, mq N ((𝒲 g).val i j) = (ρ N g).val i j := fun N g i j =>
    congrArg (fun M : GL (Fin n) (Q (MatrixPowerSeriesRing E n) N) => M.val i j) (hW g N)
  refine ⟨𝒲, fun a _ b _ => gl_ext fun N => ?_, fun g i j e => q_ext fun N => ?_, fun M => ?_, fun g i j => ?_,
    fun E' le w fd hw hm => ?_⟩
  · rw [map_mul, hW, hW, hW, (hc N).1 a trivial b trivial]
  · rw [ent, (F N).2 g i j e, map_zero]
  · obtain ⟨U, hU, e⟩ := (hc M).2.1 (M + 1)
    have p0 : ((p : Q (MatrixPowerSeriesRing E n) M)) ^ (M + 1) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (M + 1))), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (by simpa using (MatrixPowerSeriesRing E n).lam (p : LocalLiftingRing.OE E) (by simpa using LocalLiftingRing.norm_l (l := p))) _
    refine ⟨U, hU, fun g hg i j => Ideal.pow_le_pow_right (Nat.le_succ M) (Ideal.Quotient.eq.1 ?_)⟩
    obtain ⟨c, hc⟩ := e g hg trivial i j
    rw [p0, zero_mul, Matrix.sub_apply, sub_eq_zero, ← ent] at hc
    refine hc.trans ?_
    simp only [Matrix.one_apply]; split_ifs <;> simp
  · have := ent 0 g i j
    rw [r0] at this
    simpa using Ideal.Quotient.eq.1 this
  · have Fr := AinfFrobeniusEquations.IsFontaineLaffaille.map (rd E') (AinfFrobeniusEquations.IsFontaineLaffaille.map (inc le) F0.fl)
    have eX : GeneralLinearGroup.map (rd E').toRingHom (GeneralLinearGroup.map (inc le).toRingHom X0) =
        GeneralLinearGroup.map (rd E').toRingHom (GeneralLinearGroup.map w.toRingHom u.unit) :=
      Units.ext (Matrix.ext fun i j => (Ideal.Quotient.eq.2 (by
        have := hm _ (hx i j)
        rwa [map_sub, hw] at this)).symm)
    rw [eX] at Fr
    obtain ⟨ρs, Ys, Fs, e1, e2⟩ := ((fLex p n h (OE E') _ μ ⟨PadicHodge.W.fin_OE E', locO E'⟩ hh F0.fl.le).2.2 _
      (rd E')).2 Ideal.Quotient.mk_surjective
      (Ideal.Quotient.nontrivial_iff.2 (maximalIdeal.isMaximal _).ne_top) _ _ Fr
    obtain ⟨e, e3, e4⟩ := spec_app hh u.unit 𝒲 Y (fun N => by
      rw [show BreuilKisin.psh (mq N).toRingHom 𝒲 = ρ N from funext fun g => hW g N]; exact (F N).1) Y0 ys le w hw hm Fs e2
    refine ⟨_, ρs, Ys, e, fun i j => ?_, Fs, e1, e2, e3, e4⟩
    change w (x i j) = _
    simp only [x, Matrix.of_apply, map_add, hw]
    split_ifs
    exacts [rfl, by rw [map_zero]]
end TotallyRealModularity.FontaineLaffaille.m
end
end
