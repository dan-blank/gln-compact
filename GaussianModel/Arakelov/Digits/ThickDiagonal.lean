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

abbrev Big (t : ℕ) (a : X.G) := Above S.m t a

def expand (a) : (S.F.V a → S.R α) →ₗ[S.R α] Series d (S.R α) := Fintype.linearCombination _ fun p => (S.T α).θ (S.π α (S.F.vec a p))

def row (t : ℕ) (a) : S.𝒜.Sub (S.F.V a) := fun α => (cut t ∘ₗ S.expand α a).ker

variable {t : I → ℕ} {a : I → X.G} (ht : Short u t) (ha : ShortDeg u a)

include ht ha

end Setup
end Arakelov.Digit
