import Mathlib
section
open Filter MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
abbrev W (n : ℕ) := Fin n → ℤ
abbrev IntLaurentPolynomialRing (n : ℕ) := AddMonoidAlgebra ℤ (W n)
section
variable {n : ℕ}
def laurentMonomial₃ (w : W n) : IntLaurentPolynomialRing n := AddMonoidAlgebra.single w 1
def er (r : Fin n) : W n := Pi.single r 1
def e1 (n : ℕ) : IntLaurentPolynomialRing n := ∑ r, laurentMonomial₃ (er r)
def HasNonnegCoeffs (f : IntLaurentPolynomialRing n) : Prop := ∀ w, 0 ≤ f.coeff w
def pw (s : Perm (Fin n)) : W n →+ W n := ⟨⟨fun w => w ∘ s.symm, rfl⟩, fun _ _ => rfl⟩
def act (s : Perm (Fin n)) : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n := AddMonoidAlgebra.mapDomainRingHom ℤ (pw s)
def bar : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n := AddMonoidAlgebra.mapDomainRingHom ℤ (negAddMonoidHom : W n →+ W n)
def Lead (f : IntLaurentPolynomialRing n) (M : W n) : Prop := f.coeff M = 1 ∧ ∀ w, f.coeff w ≠ 0 → toLex w ≤ toLex M
def mass (f : IntLaurentPolynomialRing n) : ℤ := f.coeff.sum fun _ c => c
def weightMultiset₂ (f : IntLaurentPolynomialRing n) : Multiset (W n) := f.coeff.sum fun w c => c.toNat • ({w} : Multiset (W n))
def evC (x : Fin n → ℂˣ) : IntLaurentPolynomialRing n →+* ℂ := (AddMonoidAlgebra.lift ℤ ℂ (W n)
  { toFun := fun w => ((∏ i, x i ^ (Multiplicative.toAdd w i) : ℂˣ) : ℂ)
    map_one' := by simp
    map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }).toRingHom
end
abbrev T (n : ℕ) := UnitAddTorus (Fin n)
def dz (n : ℕ) : Measure (T n) := Measure.pi fun _ => AddCircle.haarAddCircle
def ev {n : ℕ} (t : T n) : IntLaurentPolynomialRing n →+* ℂ := (AddMonoidAlgebra.lift ℤ ℂ (W n)
  { toFun := fun w => UnitAddTorus.mFourier (Multiplicative.toAdd w) t
    map_one' := by simp [UnitAddTorus.mFourier_zero]
    map_mul' := fun a b => by simp [UnitAddTorus.mFourier_add] }).toRingHom
def fc {n : ℕ} (f : T n → ℂ) (β : W n) : ℂ := ∫ t, f t * ev t (laurentMonomial₃ (-β)) ∂dz n
def Del (n : ℕ) : IntLaurentPolynomialRing n := ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (laurentMonomial₃ (er p.1) - laurentMonomial₃ (er p.2))
def deep : (n : ℕ) → Filter (W n)
  | 0 => ⊤
  | n + 1 => (deep n).bind fun M => atTop.map fun j : ℤ => (Fin.cons j M : W (n + 1))

structure Based (R B : Type) [CommRing R] where
  b : Module.Basis B ℤ R
  o : B
  bo : b o = 1
  pos : ∀ a c e, 0 ≤ b.repr (b a * b c) e
section
variable {R B : Type} [CommRing R] {n : ℕ}
def Based.Sheet (𝓑 : Based R B) (π π' : R) (φ : R →+* IntLaurentPolynomialRing n) : Prop :=
  (∀ a, HasNonnegCoeffs (φ (𝓑.b a)) ∧ φ (𝓑.b a) ≠ 0) ∧ φ π = e1 n ∧ φ π' = bar (e1 n)
end
structure Dat (R B : Type) [CommRing R] extends Based R B where
  d : B → B
  θ : R →+* R
  θb : ∀ a, θ (b a) = b (d a)
  dd : ∀ a, d (d a) = a
  tr : ∀ a c, b.repr (b a * b c) o = if c = d a then 1 else 0
  π : R
  πp : ∀ c, 0 ≤ b.repr π c
  gen : ∀ a, ∃ i j : ℕ, 0 < b.repr (π ^ i * θ π ^ j) a
section
variable {R B : Type} [CommRing R]
def Dat.ip (D : Dat R B) (x y : R) : ℤ := D.b.repr (x * D.θ y) D.o
def Dat.Sh (D : Dat R B) {n : ℕ} (φ : R →+* IntLaurentPolynomialRing n) : Prop := D.toBased.Sheet D.π (D.θ D.π) φ
structure Gal (D : Dat R B) (n : ℕ) where
  k : R →+* IntLaurentPolynomialRing n
  v : W n → B
  G : Subgroup (Perm (Fin n))
  h : IntLaurentPolynomialRing n
  m : ℕ
  Φ : W n → IntLaurentPolynomialRing n
  sh : D.Sh k
  star : ∀ x, k (D.θ x) = bar (k x)
  mul : ∀ x, ∀ᶠ M in deep n, x * D.b (v M) = (k x).coeff.sum fun w c => c • D.b (v (M + w))
  lead : ∀ᶠ M in deep n, Lead (k (D.b (v M))) M
  uniq : ∀ φ : R →+* IntLaurentPolynomialRing n, D.Sh φ → ∃ s, ∀ x, φ x = act s (k x)
  inv : ∀ s ∈ G, ∀ x, act s (k x) = k x
  h0 : h ≠ 0
  hΦ : ∀ β, Del n ^ m * Φ β = ∑ s : G, act s (h * laurentMonomial₃ β)
  vΦ : ∀ᶠ M in deep n, k (D.b (v M)) = Φ M
  cond : ∃ f : R, k f ≠ 0 ∧ ∀ l, ∃ y, k y = k f * ∑ s : G, act s (laurentMonomial₃ l)
variable {D : Dat R B} {n : ℕ} (g : Gal D n)
def Gal.u (t : T n) : ℂ := ev t (Del n ^ g.m) / ev t g.h
def Gal.E : Prop := Function.Injective g.k ∧ (∀ s ∈ g.G, ∀ t, ‖ev t (act s g.h)‖ = ‖ev t g.h‖) ∧ MemLp g.u 2 (dz n) ∧
  (∀ x, ∫ t, ‖ev t (g.k x) * g.u t‖ ^ 2 ∂dz n ≤ (Nat.card g.G : ℝ) * D.ip x x) ∧
  ∀ x y β, g.k y = g.Φ β → (D.ip x y : ℂ) = fc (fun t => ev t (g.k x) * g.u t) β
def Gal.U : Prop := (∃ C : ℤ, ∀ β : W n, (∀ i j, i ≠ j → C ≤ |β i - β j|) →
    ∃ ρ, g.k (D.b ρ) = g.Φ β ∨ g.k (D.b ρ) = -g.Φ β) ∧
  ∀ s ∈ g.G, ∃ γ, act s g.h = laurentMonomial₃ γ * g.h ∨ act s g.h = -(laurentMonomial₃ γ * g.h)
end
section
variable {n : ℕ} (blk : Fin n → ℕ)
def Dom (l : W n) : Prop := ∀ i j, i ≤ j → blk i = blk j → l j ≤ l i
end
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

theorem laurentMonomial_add (a b : W n) : laurentMonomial₃ (a + b) = laurentMonomial₃ a * laurentMonomial₃ b := by
  simp [laurentMonomial₃, AddMonoidAlgebra.single_mul_single]

@[simp] theorem laurentMonomial_zero₄ : laurentMonomial₃ (0 : W n) = 1 := rfl

theorem laurentMonomial_mul_neg (a : W n) : laurentMonomial₃ a * laurentMonomial₃ (-a) = 1 := by
  rw [← laurentMonomial_add]; simp

theorem isUnit_laurentMonomial (a : W n) : IsUnit (laurentMonomial₃ a) := IsUnit.of_mul_eq_one _ (laurentMonomial_mul_neg a)

theorem laurentMonomial_ne_zero (a : W n) : laurentMonomial₃ a ≠ 0 := (isUnit_laurentMonomial a).ne_zero

theorem coeff_laurentMonomial (a w : W n) : (laurentMonomial₃ a).coeff w = if a = w then 1 else 0 := by
  simp [laurentMonomial₃, Finsupp.single_apply]

@[simp] theorem coeff_laurentMonomial_self (a : W n) : (laurentMonomial₃ a).coeff a = 1 := by simp [coeff_laurentMonomial]

theorem laurentMonomial_injective : Function.Injective (laurentMonomial₃ : W n → IntLaurentPolynomialRing n) := fun a b h => by
  have := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff a) h
  simp only [coeff_laurentMonomial_self, coeff_laurentMonomial] at this
  by_contra hab
  simp [Ne.symm hab] at this

theorem basisWeight_injective : Function.Injective (er : Fin n → W n) := fun a b h => by
  have := congrFun h a
  by_contra hab
  simp [er, hab] at this

theorem eq_sum_smul_laurentMonomial (f : IntLaurentPolynomialRing n) : f = f.coeff.sum fun w c => c • laurentMonomial₃ w := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  simp [laurentMonomial₃, AddMonoidAlgebra.smul_single]

theorem IntLaurentPolynomialRing.ind {P : IntLaurentPolynomialRing n → Prop} (f : IntLaurentPolynomialRing n) (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g))
    (hm : ∀ w (c : ℤ), P (c • laurentMonomial₃ w)) : P f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd f g hf hg
  | single a b => simpa [laurentMonomial₃, AddMonoidAlgebra.smul_single] using hm a b

theorem laurent_ringHom_ext_monomial {R : Type*} [Ring R] {φ ψ : IntLaurentPolynomialRing n →+* R} (h : ∀ w, φ (laurentMonomial₃ w) = ψ (laurentMonomial₃ w)) : φ = ψ := by
  refine RingHom.ext fun f => ?_
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f g hf hg => simp [hf, hg]
  | hm w c => simp [map_zsmul, h]

theorem coeff_laurentMonomial_mul (a : W n) (f : IntLaurentPolynomialRing n) (w : W n) : (laurentMonomial₃ a * f).coeff w = f.coeff (w - a) := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f g hf hg => simp [mul_add, hf, hg]
  | hm v c =>
    rw [mul_smul_comm, ← laurentMonomial_add, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul]
    simp only [Finsupp.smul_apply, coeff_laurentMonomial]
    congr 1
    simp only [eq_sub_iff_add_eq, add_comm]

@[simp] theorem permWeight_apply₂ (s : Perm (Fin n)) (w : W n) (i : Fin n) : pw s w i = w (s⁻¹ i) := rfl

@[simp] theorem permWeight_one (w : W n) : pw 1 w = w := rfl

theorem permWeight_mul (s t : Perm (Fin n)) (w : W n) : pw (s * t) w = pw s (pw t w) := rfl

theorem permWeight_inv_permWeight (s : Perm (Fin n)) (w : W n) : pw s⁻¹ (pw s w) = w := by
  rw [← permWeight_mul]; simp

theorem permWeight_permWeight_inv (s : Perm (Fin n)) (w : W n) : pw s (pw s⁻¹ w) = w := by
  rw [← permWeight_mul]; simp

@[simp] theorem permWeight_unitVector (s : Perm (Fin n)) (r : Fin n) : pw s (er r) = er (s r) := by
  ext i
  simp only [permWeight_apply₂, er, Pi.single_apply, Perm.inv_eq_iff_eq]

@[simp] theorem act_laurentMonomial (s : Perm (Fin n)) (w : W n) : act s (laurentMonomial₃ w) = laurentMonomial₃ (pw s w) := by
  simp [act, laurentMonomial₃]

@[simp] theorem act_one (f : IntLaurentPolynomialRing n) : act 1 f = f := by
  have : act (1 : Perm (Fin n)) = RingHom.id _ := laurent_ringHom_ext_monomial fun w => by simp
  simp [this]

theorem act_mul (s t : Perm (Fin n)) (f : IntLaurentPolynomialRing n) : act (s * t) f = act s (act t f) := by
  have : act (s * t) = (act s).comp (act t) := laurent_ringHom_ext_monomial fun w => by simp [permWeight_mul]
  simp [this]

@[simp] theorem act_inv_act (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) : act s⁻¹ (act s f) = f := by
  rw [← act_mul]; simp

@[simp] theorem act_act_inv (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) : act s (act s⁻¹ f) = f := by
  rw [← act_mul]; simp

theorem coeff_act (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) (w : W n) :
    (act s f).coeff w = f.coeff (pw s⁻¹ w) := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f g hf hg => simp [hf, hg]
  | hm v c =>
    rw [map_zsmul, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul]
    simp only [Finsupp.smul_apply, act_laurentMonomial, coeff_laurentMonomial]
    congr 1
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [← h, permWeight_inv_permWeight]
    · rw [h, permWeight_permWeight_inv]

@[simp] theorem act_e1 (s : Perm (Fin n)) : act s (e1 n) = e1 n := by
  simp only [e1, map_sum, act_laurentMonomial, permWeight_unitVector]
  exact Equiv.sum_comp s fun r => laurentMonomial₃ (er r)

@[simp] theorem act_Del (s : Perm (Fin n)) : act s (Del n) = Del n := by
  simp only [Del, map_prod, map_sub, act_laurentMonomial, permWeight_unitVector]
  refine Finset.prod_equiv (s.prodCongr s) ?_ ?_
  · intro p
    simp
  · intro p _
    simp

@[simp] theorem bar_laurentMonomial (w : W n) : bar (laurentMonomial₃ w) = laurentMonomial₃ (-w) := by
  simp [bar, laurentMonomial₃]

@[simp] theorem bar_bar (f : IntLaurentPolynomialRing n) : bar (bar f) = f := by
  have : (bar : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n).comp bar = RingHom.id _ := laurent_ringHom_ext_monomial fun w => by simp
  exact congrArg (fun φ : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n => φ f) this

theorem coeff_bar (f : IntLaurentPolynomialRing n) (w : W n) : (bar f).coeff w = f.coeff (-w) := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f g hf hg => simp [hf, hg]
  | hm v c =>
    rw [map_zsmul, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul]
    simp only [Finsupp.smul_apply, bar_laurentMonomial, coeff_laurentMonomial]
    congr 1
    exact if_congr neg_eq_iff_eq_neg rfl rfl

instance isDomain_laurent : IsDomain (IntLaurentPolynomialRing n) := inferInstance

end SchurFunctorLifts
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
structure Lv0 (n : ℕ) where
  R : Type
  B : Type
  inst : CommRing R
  𝓑 : @Based R B inst
  β : @RingHom R (IntLaurentPolynomialRing n) inst.toNonAssocSemiring _
  I : Finset (Fin n)
  p : R
  pp : ∀ c, 0 ≤ 𝓑.b.repr p c
  βp : β p = bar (∑ i ∈ I, laurentMonomial₃ (er i))
  βn : ∀ a, HasNonnegCoeffs (β (𝓑.b a)) ∧ β (𝓑.b a) ≠ 0
  βI : ∀ a w, (β (𝓑.b a)).coeff w ≠ 0 → ∀ i ∉ I, w i = 0
attribute [instance] Lv0.inst
variable {n : ℕ}
namespace Lv0
variable (L : Lv0 n)
def bt (a : L.B) (d : W n) : ℕ := ((L.β (L.𝓑.b a)).coeff d).toNat
def N (a c e : L.B) : ℕ := (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c) e).toNat
def T (a c : L.B) : ℕ := (L.𝓑.b.repr (L.p * L.𝓑.b c) a).toNat
def eb (a : L.B) (d : W n) : ℕ := ∑ i ∈ L.I, L.bt a (d - er i)
def h (x : Fin n) (a : L.B) : ℤ := sSup ((fun w : W n => w x) '' ((L.β (L.𝓑.b a)).coeff.support : Set (W n)))
def mT (a : L.B) (d : W n) : ℝ≥0∞ := ∑' c, (L.T a c : ℝ≥0∞) * L.bt c d
def Cov (a : L.B) : Prop := ∀ c, 0 < L.T a c → ∃ d, 1 ≤ L.bt c d ∧ L.mT a d = L.eb a d
end Lv0
structure Lev (n : ℕ) extends Lv0 n where
  Tb : B → B → ℝ≥0∞
  ha : ∀ a c, (toLv0.T a c : ℝ≥0∞) ≤ Tb a c
  hb : ∀ a d, ∑' c, Tb a c * toLv0.bt c d ≤ toLv0.eb a d
  hc : ∀ a a' e, ∑' c, Tb a c * toLv0.N c a' e ≤ ∑' w, (toLv0.N a a' w : ℝ≥0∞) * Tb w e
namespace Lev
variable (L : Lev n)
def mTb (a : L.B) (d : W n) : ℝ≥0∞ := ∑' c, L.Tb a c * L.bt c d
def df (a : L.B) (d : W n) : ℝ≥0∞ := L.eb a d - L.mTb a d
def Gd (a : L.B) : Prop := (∀ c, 0 < L.T a c → L.Tb a c = L.T a c) ∧
  ∀ c, 0 < L.T a c → ∃ d, 1 ≤ L.bt c d ∧ L.df a d < 1 / 3
end Lev
structure PreLevelTowerStep (L L' : Lv0 n) where
  x : Fin n
  y : L.B
  rep : L'.B → ℤ → L.B
  cl : L.B → L'.R
namespace PreLevelTowerStep
variable {L L' : Lv0 n} (S : PreLevelTowerStep L L')
def classMultiplicity₂ (a : L.B) (c : L'.B) : ℕ := (L'.𝓑.b.repr (S.cl a) c).toNat
structure Ok : Prop where
  xI : S.x ∈ L.I
  I' : L'.I = L.I.erase S.x
  one_le_T_unit : 1 ≤ L.T L.𝓑.o S.y
  yx : (L.β (L.𝓑.b S.y)).coeff (er S.x) ≠ 0
  hy : L.h S.x S.y = 1
  clp : ∀ a c, 0 ≤ L'.𝓑.b.repr (S.cl a) c
  top : ∀ a d, d S.x = 0 → (L'.β (S.cl a)).coeff d = (L.β (L.𝓑.b a)).coeff (d + L.h S.x a • er S.x)
  repl : ∀ c, ∀ᶠ j in atTop, L.h S.x (S.rep c j) = j ∧ S.cl (S.rep c j) = L'.𝓑.b c ∧
    ∀ w, L.h S.x w = j + 1 → L.N S.y (S.rep c j) w = if w = S.rep c (j + 1) then 1 else 0
  clmul : ∀ a c, S.cl a * S.cl c =
    (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).sum fun e m => if L.h S.x e = L.h S.x a + L.h S.x c then m • S.cl e else 0
  clo : S.cl L.𝓑.o = 1
  classStepElementEqOne : S.cl S.y = 1
  pcl : L'.p = (L.𝓑.b.repr L.p).sum fun e m => if L.h S.x e = 0 then m • S.cl e else 0
  prod : ∀ a' (b : L.B), ∀ᶠ j in atTop, ∀ w, L.h S.x w = j + L.h S.x b →
    (L.N (S.rep a' j) b w : ℤ) = (L'.𝓑.b.repr (L'.𝓑.b a' * S.cl b)).sum fun c m => if S.rep c (j + L.h S.x b) = w then m else 0
def X {L L' : Lev n} (S : PreLevelTowerStep L.toLv0 L'.toLv0) (a : L'.B) (j : ℤ) (c : L'.B) : ℝ≥0∞ :=
  ∑' w, if L.h S.x w = j then L.Tb (S.rep a j) w * S.classMultiplicity₂ w c else 0
end PreLevelTowerStep
structure Lim where
  L : (ℤ → ℝ≥0∞) → ℝ≥0∞
  D : Filter ℤ
  Dne : D.NeBot
  Dle : D ≤ atTop
  mono : ∀ z z', (∀ᶠ j in atTop, z j ≤ z' j) → L z ≤ L z'
  add : ∀ z z', L (z + z') = L z + L z'
  const : ∀ c, L (fun _ => c) = c
  smul : ∀ c z, c ≠ ∞ → L (fun j => c * z j) = c * L z
  telescopingLe : ∀ z z' (S : ℤ → ℝ≥0∞), (∀ᶠ j in atTop, S j ≠ ∞) → (∀ᶠ j in atTop, z j + S (j + 1) ≤ z' j + S j) → L z ≤ L z'
  shift : ∀ z, (∃ (E : ℝ≥0∞) (S : ℤ → ℝ≥0∞), E ≠ ∞ ∧ (∀ᶠ j in atTop, S j ≠ ∞) ∧ ∀ᶠ j in atTop, z j + S (j + 1) ≤ E + S j) →
    L (fun j => z (j + 1)) = L z
  lim1 : ∀ z, (∃ C, C ≠ ∞ ∧ ∀ᶠ j in atTop, z j ≤ C) → (∀ᶠ j in D, z j = 0) → L z = 0
  lim2 : ∀ z t, t ≠ ∞ → (∀ᶠ j in atTop, t ≤ z j) → L z = t → ∀ ε > 0, ∀ᶠ j in D, z j < t + ε
def IsAveragedAdjacency (Λ : Lim) {L L' : Lev n} (S : PreLevelTowerStep L.toLv0 L'.toLv0) : Prop := ∀ a c, L'.Tb a c = Λ.L fun j => S.X a j c
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
def LevelHeightBasicFacts : Prop := ∀ (n : ℕ) (L : Lv0 n) (x : Fin n),
  (∀ a c e, 0 < L.N a c e → L.h x e ≤ L.h x a + L.h x c) ∧
  (∀ a, (∃ w, L.bt a w ≠ 0 ∧ w x = L.h x a) ∧ ∀ w, L.bt a w ≠ 0 → w x ≤ L.h x a) ∧
  (∀ a c d, (∑ e ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support, (L.N a c e : ℤ) * L.bt e d) =
    (L.β (L.𝓑.b a) * L.β (L.𝓑.b c)).coeff d) ∧
  (∀ a, (∀ d, L.mT a d ≠ ∞) → {c | L.T a c ≠ 0}.Finite) ∧ (∀ a c, 0 < L.T a c → L.h x a ≤ L.h x c) ∧
  ∀ a c, 0 < L.T a c → ∀ d, L.bt a d ≤ ∑ i ∈ L.I, L.bt c (d + er i)
def LevelSaturationBase : Prop := ∀ (n : ℕ) (L : Lev n) (x : Fin n) (y : L.B), x ∈ L.I → 1 ≤ L.T L.𝓑.o y → L.bt y (er x) ≠ 0 →
  L.h x y = 1 ∧ L.bt y (er x) = 1 ∧ (∀ d, L.bt y d ≤ if ∃ i ∈ L.I, d = er i then 1 else 0) ∧
  (∀ a w, L.h x a + 1 < L.h x w → L.Tb a w = 0) ∧ (∀ a w, L.h x w = L.h x a + 1 → L.Tb a w = L.N y a w) ∧
  (∀ a d, d x = L.h x a + 1 → L.df a d = 0)
def UnitElementCovered : Prop := ∀ (n : ℕ) (L : Lev n), L.Cov L.𝓑.o
def Der : Prop := ∀ (n : ℕ) (L L' : Lv0 n) (S : PreLevelTowerStep L L'), S.Ok →
  (∀ a c, ∀ᶠ j in atTop, L'.T a c = L.T (S.rep a j) (S.rep c j)) ∧
  (∀ a c, 0 < L.T a c → L.h S.x c = L.h S.x a → ∀ e, L.T a c * S.classMultiplicity₂ a e ≤ ∑ c' ∈ (L'.𝓑.b.repr (S.cl c)).support, S.classMultiplicity₂ c c' * L'.T e c') ∧
  (∀ c c', c ≠ c' → ∀ᶠ j in atTop, S.rep c j ≠ S.rep c' j) ∧
  (∀ a, S.cl a = (L.𝓑.b.repr (L.𝓑.b S.y * L.𝓑.b a)).sum fun e m => if L.h S.x e = L.h S.x a + 1 then m • S.cl e else 0) ∧
  (∀ a c d, d S.x = 0 → S.classMultiplicity₂ a c * L'.bt c d ≤ L.bt a (d + L.h S.x a • er S.x)) ∧
  (∀ a d, d S.x = 0 → (L.bt a (d + L.h S.x a • er S.x) : ℤ) = ∑ c ∈ (L'.𝓑.b.repr (S.cl a)).support, (S.classMultiplicity₂ a c : ℤ) * L'.bt c d) ∧
  ∀ a' s' (b : L.B), 0 < L'.𝓑.b.repr (L'.𝓑.b a' * S.cl b) s' → ∀ᶠ j in atTop, 0 < L.N (S.rep a' j) b (S.rep s' (j + L.h S.x b))
def Hyp {n : ℕ} (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0) : Prop := LevelHeightBasicFacts ∧ LevelSaturationBase ∧ Der ∧ S.Ok ∧ IsAveragedAdjacency Λ S
def Star : Prop := ∀ (n : ℕ) (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0), Hyp Λ L L' S → ∀ a, ∀ᶠ j in atTop, ∀ d, d S.x = 0 →
  (∑' c, S.X a j c * L'.bt c d) + L.bt (S.rep a (j + 1)) (d + j • er S.x) + L.df (S.rep a j) (d + j • er S.x) =
    L'.eb a d + L.bt (S.rep a j) (d + (j - 1) • er S.x)
def L3 : Prop := ∀ (n : ℕ) (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0), Hyp Λ L L' S → Star → ∀ a,
  (∀ᶠ j in atTop, ∀ d, d S.x = 0 → L.df (S.rep a (j + 1)) (d + (j + 1) • er S.x) ≤ L.df (S.rep a j) (d + j • er S.x) ∧
    ∀ c, 1 ≤ L'.bt c d → ∃ (k : ℤ) (δ : ℝ), 0 ≤ δ ∧
      δ ≤ (L.df (S.rep a j) (d + j • er S.x)).toReal - (L.df (S.rep a (j + 1)) (d + (j + 1) • er S.x)).toReal ∧
      (S.X a (j + 1) c).toReal - (S.X a j c).toReal = k + δ) ∧
  ∀ d, d S.x = 0 → ∀ ε > 0, ∀ᶠ j in atTop, L.df (S.rep a j) (d + j • er S.x) ≤ L'.df a d + ε
def StepL4 : Prop := ∀ (n : ℕ) (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0), Hyp Λ L L' S → Star → L3 →
  ∀ a', L'.Cov a' → ∀ᶠ j in atTop, L.Gd (S.rep a' j) ∧
    (∀ w, L.h S.x w = j → 0 < L.T (S.rep a' j) w → ∃ c, w = S.rep c j ∧ S.cl w = L'.𝓑.b c ∧ L'.T a' c = L.T (S.rep a' j) w) ∧
    (1 ≤ L.T (S.rep a' j) (S.rep a' (j + 1)) → L.Cov (S.rep a' j))
def StepGood : Prop := ∀ (n : ℕ) (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0), Hyp Λ L L' S → Star → L3 →
  ∀ a', L'.Gd a' → ∀ᶠ j in Λ.D, L.Gd (S.rep a' j) ∧
    ∀ w, L.h S.x w = j → 0 < L.T (S.rep a' j) w → ∃ c, S.cl w = L'.𝓑.b c ∧ L'.T a' c = L.T (S.rep a' j) w
def Pull : Prop := ∀ (n : ℕ) (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0), Hyp Λ L L' S → ∀ a' c (C : ℝ≥0∞), C ≠ ∞ →
  0 < L'.Tb a' c → (∀ᶠ j in atTop, S.X a' j c ≤ C) → ∀ J ∈ Λ.D, ∃ j ∈ J, ∃ w, L.h S.x w = j ∧ 0 < L.Tb (S.rep a' j) w ∧ 0 < S.classMultiplicity₂ w c
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL

namespace LevelAdjacencyFiniteness
variable {n : ℕ} (L : Lv0 n)

theorem weightMult_cast (a : L.B) (d : W n) : (L.bt a d : ℤ) = (L.β (L.𝓑.b a)).coeff d :=
  Int.toNat_of_nonneg ((L.βn a).1 d)

theorem N_cast (a c e : L.B) : (L.N a c e : ℤ) = L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c) e :=
  Int.toNat_of_nonneg (L.𝓑.pos a c e)

theorem weightMult_ne_zero_iff (a : L.B) (d : W n) : L.bt a d ≠ 0 ↔ (L.β (L.𝓑.b a)).coeff d ≠ 0 := by
  have := weightMult_cast L a d
  constructor <;> intro h <;> omega

end LevelAdjacencyFiniteness
end SchurFunctorLifts.LL
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL.BasedRingExistence
variable {R B : Type} [CommRing R] (𝓑 : Based R B) (h : B → ℤ)

variable {𝓑 h}

variable (𝓑 h)

def G (_ : Based R B) (_ : B → ℤ) : Type := B →₀ ℤ

instance : AddCommGroup (G 𝓑 h) := inferInstanceAs (AddCommGroup (B →₀ ℤ))

variable {𝓑 h}

end SchurFunctorLifts.LL.BasedRingExistence
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
variable {n : ℕ}
structure LevelTower₂ (n : ℕ) where
  Λ : Lim
  L : ℕ → Lev n
  S : ∀ l, PreLevelTowerStep (L l).toLv0 (L (l + 1)).toLv0
namespace LevelTower₂
variable (t : LevelTower₂ n)
def Ok (l : ℕ) : Prop := (t.S l).Ok ∧ IsAveragedAdjacency t.Λ (t.S l)
def Up (m : ℕ) : Prop := ∀ l < m, t.Ok l
def x (l : ℕ) : Fin n := (t.S l).x
def sg (c : ∀ l, (t.L l).B) : (k l : ℕ) → (ℕ → ℤ) → (t.L l).B
  | 0, l, _ => c l
  | k + 1, l, M => (t.S l).rep (sg c k (l + 1) M) (M l)
def s (k l : ℕ) (M : ℕ → ℤ) : (t.L l).B := t.sg (fun l => (t.L l).𝓑.o) k l M
def wt (k l : ℕ) (M : ℕ → ℤ) : W n := ∑ q ∈ Ico l (l + k), M q • er (t.x q)
def Base : Prop := (t.L 0).I = univ ∧ (∀ a c, (t.L 0).Tb a c = (t.L 0).T a c) ∧
  ∀ a, ∑' c, ((t.L 0).T a c : ℝ≥0∞) ^ 2 = ∑' c, ((t.L 0).T c a : ℝ≥0∞) ^ 2
end LevelTower₂
def dl (r : ℕ) : ℕ → ℤ := Pi.single r 1
def dp : (k l : ℕ) → (ℕ → ℤ) → Filter (ℕ → ℤ)
  | 0, _, M => pure M
  | k + 1, l, M => (dp k (l + 1) M).bind fun M' => atTop.map fun j => Function.update M' l j
def D (k l : ℕ) : Filter (ℕ → ℤ) := ⨆ M, dp k l M
namespace LevelTower₂
variable (t : LevelTower₂ n)
def P (k l : ℕ) (M : ℕ → ℤ) : Prop :=
  (∀ r ∈ Ico l (l + k), 1 ≤ (t.L l).T (t.s k l M) (t.s k l (M + dl r))) ∧ (t.L l).Cov (t.s k l M)
def H (m : ℕ) : Prop := ∀ l ≤ m, ∀ᶠ M in D (m - l) l, t.P (m - l) l M
def Edge (m l : ℕ) : Prop := ∀ᶠ M in D (m - l) l, 1 ≤ (t.L l).T (t.s (m - l) l M) (t.s (m - l) l (M + dl l))
end LevelTower₂
def StepLemmas : Prop := LevelHeightBasicFacts ∧ LevelSaturationBase ∧ UnitElementCovered ∧ Der ∧ Star ∧ L3 ∧ StepL4 ∧ StepGood ∧ Pull
def DpL : Prop := (∀ k l, (D k l).NeBot) ∧
  (∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D k l, p M) → ∀ r ∈ Ico l (l + k), ∀ᶠ M in D k l, p (M + dl r)) ∧
  (∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D k l, p M) → ∀ w : ℕ → ℤ, (∀ q, w q ≠ 0 → q ∈ Ico l (l + k)) → ∀ᶠ M in D k l, p (M + w)) ∧
  (∀ k k' l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D (k + k') l, p M) ↔ ∀ᶠ M in D k' (l + k), ∀ᶠ M' in dp k l M, p M') ∧
  (∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D (k + 1) l, p M) ↔ ∀ᶠ M in D k (l + 1), ∀ᶠ j in atTop, p (Function.update M l j)) ∧
  (∀ k l M (p : (ℕ → ℤ) → Prop), (∀ᶠ M' in dp k l M, p M') → ∀ᶠ M' in dp k l M, ∀ q, q ∉ Ico l (l + k) → M' q = M q) ∧
  (∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D k l, p M) → ∀ a : ℕ → ℤ, ∀ᶠ M in D k l, ∀ M', (∀ q ∈ Ico l (l + k), M' q = M q) →
    (∀ q, q ∉ Ico l (l + k) → M' q = a q) → p M') ∧
  ∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D (k + 1) l, p M) → ∀ᶠ M in D (k + 1) l, ∀ i : ℕ, p (M + (i : ℤ) • dl l)
def TowerVariableSets : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m : ℕ), StepLemmas → t.Up m →
  (∀ l ≤ m, (t.L l).I = (t.L 0).I \ (range l).image t.x) ∧ (∀ l < m, t.x l ∈ (t.L l).I) ∧ Set.InjOn t.x (range m)
def Lat : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m : ℕ), StepLemmas → t.Up m → ∀ (c : ∀ l, (t.L l).B) (k l : ℕ), l + k ≤ m →
  ∀ᶠ M in D k l,
    (0 < k → (t.L l).h (t.x l) (t.sg c k l M) = M l ∧ (t.S l).cl (t.sg c k l M) = (t.L (l + 1)).𝓑.b (t.sg c (k - 1) (l + 1) M)) ∧
    (∀ d, (∀ q ∈ Ico l (l + k), d (t.x q) = 0) → (t.L l).bt (t.sg c k l M) (t.wt k l M + d) = (t.L (l + k)).bt (c (l + k)) d) ∧
    ∀ w, (t.L l).bt (t.sg c k l M) w ≠ 0 → (∀ q ∈ Ico l (l + k), w (t.x q) = M q) ∨
      ∃ r ∈ Ico l (l + k), (∀ q ∈ Ico l r, w (t.x q) = M q) ∧ w (t.x r) < M r
def IndStep : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m l0 : ℕ), StepLemmas → t.Up m → l0 < m →
  (∀ᶠ M in D (m - (l0 + 1)) (l0 + 1), t.P (m - (l0 + 1)) (l0 + 1) M) → t.Edge m l0 → ∀ᶠ M in D (m - l0) l0, t.P (m - l0) l0 M
def EdgeAtBaseLevel : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m : ℕ), StepLemmas → t.Up m → 0 < m → t.Base → t.Edge m 0
def L6 : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m l0 : ℕ), StepLemmas → t.Up m → l0 < m → t.H l0 → ∀ l < l0,
  ∀ᶠ M in D (m - (l + 1)) (l + 1), ∃ C : ℕ, ∀ᶠ j in atTop,
    (t.L l).eb (t.s (m - l) l (Function.update M l j)) (t.wt (m - l) l (Function.update M l j) + er (t.x l0)) ≤ C
def EdgeAtIntermediateLevel : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m l0 : ℕ), StepLemmas → t.Up m → t.Base → 0 < l0 → l0 < m → t.H l0 → L6 →
  (∀ᶠ M in D (m - (l0 + 1)) (l0 + 1), t.P (m - (l0 + 1)) (l0 + 1) M) → t.Edge m l0
end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
def Ind : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m : ℕ), StepLemmas → t.Up m → t.Base → t.H m
end SchurFunctorLifts.LL
end
end
