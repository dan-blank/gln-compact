import GaussianModel.Arakelov.Digits.SquareOfVariety
import GaussianModel.Arakelov.Digits.Subbundles
import GaussianModel.Arakelov.Digits.JetSymmetry

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open MvPowerSeries (C coeff monomial)
variable {k I : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {u : I → ℕ}

variable (d X) in
structure Setup where
  {σ : Type}
  [fintype : Fintype σ]
  [order : LinearOrder σ]
  x : X.System σ
  pos (a) : 0 < e.degree x.deg a
  irr (j) : x.val j ∈ X.irr.radical
  𝒜 : Etale d X x.deg
  F : Frame X d

attribute [instance] Setup.fintype Setup.order

namespace Setup
scoped instance : X.Projective := base.projective

variable (S : Setup d X) (α : S.𝒜.ι) {t : ℕ} {a b g : X.G} {f : (X.prod X).A}

abbrev R := S.𝒜.R α
abbrev π := S.𝒜.π α

@[irreducible] def T : Taylor k (S.R α) d := (nonempty_taylor (S.𝒜.etale α).choose_spec).some

@[irreducible] def jet : (X.prod X).A →ₐ[k] Series d (S.R α) :=
  Algebra.TensorProduct.productMap (.comp ⟨(S.T α).θ, (S.T α).linear⟩ (S.π α)) ((IsScalarTower.toAlgHom ..).comp (S.π α))

@[simp] theorem jet_left (a) : S.jet α (left a) = (S.T α).θ (S.π α a) := by rw [jet]; exact Algebra.TensorProduct.productMap_left_apply ..
@[simp] theorem jet_right (a) : S.jet α (right a) = C (S.π α a) := by rw [jet]; exact Algebra.TensorProduct.productMap_right_apply ..

def leftForm (j : S.σ) : (X.prod X).Form := ⟨_, _, left_deg (S.x.mem j)⟩

theorem noZero : (X.prod X).NoZero S.leftForm := (X.fst X).irr_le.trans (Ideal.radical_le_radical_iff.2
  ((Ideal.map_mono S.x.irr_le).trans ((Ideal.map_radical_le _).trans_eq (by rw [Ideal.map_span, ← Set.range_comp]; rfl))))

def Above (m t : ℕ) (a : X.G) : Prop := ∀ i, m * (t + 1) ≤ e.degree a i

omit base in
theorem Above.mono {m m' t t' : ℕ} (h : Above m t a) (l : m' ≤ m) (l' : t' ≤ t) (p : 0 ≤ e.degree (b - a)) : Above m' t' b :=
  fun i => le_trans (by gcongr) ((h i).trans (by simpa using p i))

structure Large (m : ℕ) : Prop where
  koszul {I : Type} {u t n : I → ℕ} {a b : I → X.G} {c : I → Finset S.σ → (X.prod X).A} :
    letI P (c : I → Finset S.σ → (X.prod X).A) := ∀ T, InPower u (diagonal X) (fun i => (a i + (#T * n i) • S.x.deg, b i)) t (c · T)
    ShortDeg u a → ShortDeg u b → Short u t → Short u n → (∀ i, Above m (t i) (a i) ∧ Above m (t i) (b i)) → P c →
      (∀ i, Koszul.d (fun j => left (S.x.val j) ^ n i) (c i) = 0) → ∃ y, P y ∧ ∀ i, Koszul.d (fun j => left (S.x.val j) ^ n i) (y i) = c i
  frac (α w) : Above m 0 w → ∃ b ∈ X.deg w, IsUnit (S.π α b) ∧ ∀ j, ∃ a ∈ X.deg w, S.π α a = S.π α b * (S.T α).z j

theorem exists_large : ∃ m, S.Large m := by
  obtain ⟨m, H⟩ := exists_koszul_power (diagonal X) S.noZero fun _ => Sum.rec (S.pos · |>.le) fun a => (congrFun (map_zero e.degree) a).ge
  choose r g a unit ha eq using fun α => (S.𝒜.chart α).exists_vector (Option.elim · 1 (S.T α).z)
  obtain ⟨m', l, big⟩ := ((eventually_ge_atTop m).and (eventually_all.2 fun α => eventually_all.2 fun i =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (e.degree (g α) i))).exists
  refine ⟨m', fun {I u t n a b c} ha hb ht hn large => ?_, fun α w large => ?_⟩
  · have deg (i) (T : Finset S.σ) : (a i + (#T * n i) • S.x.deg, b i) = (show (X.prod X).G from (a i, b i)) + ∑ j ∈ T, n i • (S.leftForm j).deg :=
      show _ = (a i, b i) + ∑ j ∈ T, n i • (S.x.deg, (0 : X.G)) by simp [mul_smul]
    simpa only [deg] using! H I u t _ (fun _ => n) c (ha.prod hb) ht
      (fun i => Sum.rec ((large i).1.mono l le_rfl (by simp)) ((large i).2.mono l le_rfl (by simp))) fun _ => hn
  obtain ⟨c, hc, u⟩ := S.𝒜.unit α (w - g α) fun i => by simpa using (big α i).trans (by simpa using large i)
  replace eq (j) : S.π α (a α j) = r α * j.elim 1 (S.T α).z := congrFun (eq α) j
  exact ⟨_, X.mul_mem hc (ha α none), by simpa [eq] using u.mul (unit α), fun j => ⟨_, X.mul_mem hc (ha α j), by simp [eq, mul_assoc]⟩⟩

def m : ℕ := S.exists_large.choose

theorem large : S.Large S.m := S.exists_large.choose_spec

abbrev Big (t : ℕ) (a : X.G) := Above S.m t a

theorem exists_monomials {w} (big : S.Big 0 w) : ∃ (Z : ∀ t, Mono d t → (X.prod X).A) (r : S.R α), Digits (I := Σ t, Mono d t) (·.1) (Z _ ·.2) ∧ IsUnit r ∧
    ∀ t γ, Z t γ ∈ (X.prod X).deg (t • w, t • w) ∧ S.jet α (Z t γ) = monomial γ.1 (r ^ t) * (S.T α).θ (r ^ t) := by
  obtain ⟨b, hb, unit, H⟩ := S.large.frac α w big
  choose a ha eq using H
  refine ⟨fun t γ => (left b * right b) ^ (t - γ.1.degree) * ∏ j, (left (a j) * right b - left b * right (a j)) ^ γ.1 j, _, (Digits.power _ (Short.refl.mono (by simp))).mul
    (.finset_prod fun j _ => .power _ (Short.refl.mono fun p => (Finsupp.le_degree ..).trans p.2.2.le)), unit, fun t γ => ⟨?_, ?_⟩⟩
  · have both {a b} (p : a ∈ X.deg w) (q : b ∈ X.deg w) : left a * right b ∈ (X.prod X).deg (w, w) := mul_deg (left_deg p) (right_deg q)
    refine (X.prod X).mul_mem ((X.prod X).pow_mem (both hb hb) _) (SetLike.prod_pow_mem_graded _ _ _ _ fun j _ => sub_mem (both (ha j) hb) (both hb (ha j))) ?_
    rw [← sum_smul, ← add_smul, ← Finsupp.degree_eq_sum, Nat.sub_add_cancel γ.2.le]; rfl
  have this j : S.jet α (left (a j) * right b - left b * right (a j)) = S.jet α (left b * right b) * .X j := by simp [eq, Taylor.θ_z]; ring
  simp only [map_mul _ (_ ^ _), map_prod, map_pow, this, mul_pow _ (MvPowerSeries.X _), prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← Finsupp.degree_eq_sum, pow_sub_mul_pow _ γ.2.le, MvPowerSeries.monomial_eq']
  simp; ring

def expand (a) : (S.F.V a → S.R α) →ₗ[S.R α] Series d (S.R α) := Fintype.linearCombination _ fun p => (S.T α).θ (S.π α (S.F.vec a p))

theorem expand_gather (v) : S.expand α a (S.π α ∘ v) = S.jet α (S.F.gather v) := by
  simp [expand, Frame.gather_eq, Fintype.linearCombination_apply, MvPowerSeries.smul_eq_C_mul, mul_comm]

theorem expand_push (m : f ∈ (X.prod X).deg (b - a, g)) (v) : S.expand α b (S.𝒜.lin α (S.F.push a b f) v) = S.expand α a v * S.jet α f := by
  rw [vecMulLinear_apply, vecMul_eq_sum, map_sum, expand.eq_1 S α a, Fintype.linearCombination_apply, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_mul_assoc, ← jet_left, ← map_mul, ← S.F.gather_coords (g := b) (mul_deg (left_deg (S.F.vec_mem a p)) m (by abel) rfl), ← expand_gather]; rfl

def row (t : ℕ) (a) : S.𝒜.Sub (S.F.V a) := fun α => (cut t ∘ₗ S.expand α a).ker

variable {t : I → ℕ} {a : I → X.G} (ht : Short u t) (ha : ShortDeg u a)

include ha in
theorem exists_unit (pos : ∀ i, 0 ≤ e.degree (a i)) : ∃ f, Digits u f ∧ Units u (S.π α <| f ·) ∧ ∀ i, f i ∈ X.deg (a i) := by
  choose y mem unit using fun j => S.𝒜.unit α (e.degree.symm (Pi.single j 1)) (by simp)
  have short (j) : Short u fun i => (e.degree (a i) j).natAbs := ha ((Pi.evalAddMonoidHom _ j).comp e.degree.toAddMonoidHom)
  refine ⟨_, .finset_prod (s := univ) fun j _ => .power (y j) (short j),
    by simpa [prod_fn] using Finset.prod_induction (s := univ) _ (Units u) (fun _ _ => .mul) .one fun j _ => Units.power (unit j) (short j), fun i => ?_⟩
  convert SetLike.prod_pow_mem_graded X.deg _ _ _ (F := univ) fun j _ => mem j
  exact e.degree.injective (funext fun j => .symm (by simpa [Pi.single_apply] using pos i j))

include ht ha

theorem tidy_expand : Tidy u fun i => cut (t i) ∘ₗ S.expand α (a i) := fun _ e v h => .of fun e' γ =>
  have := S.F.cardHasFewDigits_of_shortDeg ((ha.comp e).comp e')
  ((Admits.sum (f := fun j p => C (v (e' j) p) * (S.T α).θ (S.π α (S.F.vec _ p))) ((Admits.C (h.seq ..)).mul ((S.T α).digits ((S.F.vec_digits _ (ha.comp _)).map _)))).congr
    (g := fun j => S.expand α _ (v (e' j))) (by simp [expand, Fintype.linearCombination_apply, MvPowerSeries.smul_eq_C_mul])).cut (ht.comp _) γ

theorem exists_jet (big : ∀ i, S.Big (t i) (a i)) : ∃ s : ∀ i, (Mono d (t i) → S.R α) →ₗ[S.R α] S.F.V (a i) → S.R α, Tidy u (s ·) ∧ ∀ i y, cut _ (S.expand α _ (s i y)) = y := by
  have := cardHasFewDigits_monomials_of_short (d := d) ht
  refine Covers.lift (f := fun i => cut (t i) ∘ₗ S.expand α (a i)) (L := fun _ => ⊤) (fun J φ y hy _ => ?_) (fun _ => .id) .id (by simp)
  obtain ⟨Z, r, hZ, unit, spec⟩ := S.exists_monomials α (w := e.degree.symm S.m) (by simp [Above])
  obtain ⟨l, hl, ul, ml⟩ := S.exists_unit α (ha.sub (.smul ht (e.degree.symm S.m))) fun i j => by have := big i j; simp; nlinarith
  obtain ⟨w, hw, inv⟩ := (ul.mul (.power unit ht)).inv
  obtain ⟨w', hw', inv'⟩ := (Units.power unit ht).inv
  let c (j) := cut (t (φ j)) (poly (y j) * (S.T α).θ (w (φ j)))
  have := this.comp φ
  refine ⟨fun j => (w' (φ j) • c j) ᵥ* .of fun γ => S.π α ∘ S.F.coords _ (left (l (φ j)) * Z _ γ),
    .vecMul (.smul (.of fun e γ => (((admits_poly hy (ht.comp φ)).mul ((S.T α).digits (hw.comp φ))).comp e).cut (ht.comp _) γ) (hw'.comp φ))
      (.of fun e γ p => (S.F.coords_digits p (ha.comp _) (((hl.comp _).map left).mul ((hZ.comp fun j => ⟨_, γ j⟩).unit (ht.comp _)))).map (S.π α)), fun j => ⟨trivial, ?_⟩⟩
  have := cut_mul (cut_poly (c j)) ((S.T α).θ (S.π α (l (φ j)) * r ^ t (φ j)))
  rw [mul_assoc, ← map_mul, inv, map_one, mul_one, cut_poly] at this
  refine .trans (congrArg (cut _) (show S.expand α _ (_ ᵥ* _) = _ from ?_)) this
  rw [vecMul_eq_sum, map_sum, poly_apply, sum_mul]
  refine sum_congr rfl fun γ _ => (map_smul ..).trans ((congrArg _ (S.expand_gather ..)).trans ?_)
  rw [S.F.gather_coords (mul_deg (left_deg (ml _)) (spec _ γ).1 (by abel) rfl), map_mul, (spec ..).2, ← mul_one (c j γ), ← inv' (φ j)]
  simp [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.monomial_eq']; ring

end Setup
end Arakelov.Digit
