import GaussianModel.Arakelov.Digits.ThickDiagonal
import GaussianModel.Arakelov.Digits.Regularity

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
variable {k I σ R : Type} [CommRing k] [CommRing R] {d : ℕ} {X : Variety k}

theorem Tidy.entry {A J : Type} [CommRing A] {u : I → ℕ} {V W : I → Type} {f : ∀ i, (V i → A) → W i → R} (h : Tidy u f) (e : J → I) (v : ∀ j, V (e j) → A) (w : ∀ j, W (e j))
    (hv : Digits₁ (u <| e ·) v) : Digits (u <| e ·) fun j => f (e j) (v j) (w j) := (h e hv).seq _root_.id w

def each (U : Type) {V W : Type} (f : (V → R) →ₗ[R] W → R) : (U × V → R) →ₗ[R] U × W → R := .pi fun q => .proj q.2 ∘ₗ f ∘ₗ .funLeft R R (q.1, ·)

theorem Tidy.each {u : I → ℕ} (U : I → Type) {V W : I → Type} {f : ∀ i, (V i → R) →ₗ[R] W i → R} (h : Tidy u (f ·)) : Tidy u fun i => each (U i) (f i) :=
  fun _ e v hv => .of fun φ q => h.entry (e <| φ ·) (fun j p => v (φ j) ((q j).1, p)) (q · |>.2) (.of fun _ _ => hv.seq ..)

theorem KoszulExactOn.top [Fintype σ] [LinearOrder σ] {V : I → Type} {s : I → σ → R} {P : ℕ → (∀ i, V i → R) → Prop} (h : KoszulExactOn s P) (zero : ∀ q, P q fun _ _ => 0) {v}
    (m : P (Fintype.card σ) v) : ∃ y : σ → _, (∀ j, P (Fintype.card σ - 1) (y j)) ∧ ∀ i w, v i w = ∑ j, Koszul.sign j univ * s i j * y j i w := by
  obtain ⟨b, p, e⟩ := h (fun i w => Pi.single univ (v i w)) (fun T => by by_cases T = univ <;> simp [*])
    fun _ _ => funext fun T => sum_eq_zero fun j _ => by simp [show T.erase j ≠ univ from fun e => by simpa using congr(j ∈ $e)]
  exact ⟨fun j i w => b i w (univ.erase j), fun j => by simpa using p (univ.erase j), fun i w => by simpa [Koszul.d_apply, mul_assoc] using (congrFun (e i w) univ).symm⟩

section
variable {V : Type} {h : X.G} {𝒜 : Atlas X h}

def sec (K : 𝒜.Sub V) (g : X.G) : Submodule k (V → X.A) := (.pi .univ fun _ => X.deg g) ⊓ ⨅ α, ((K α).restrictScalars k).comap ((𝒜.π α).toLinearMap.compLeft V)

theorem mem_sec {K : 𝒜.Sub V} {g v} : v ∈ sec K g ↔ (∀ p, v p ∈ X.deg g) ∧ ∀ α, 𝒜.π α ∘ v ∈ K α := by simp [sec, LinearMap.compLeft]

attribute [irreducible] sec

theorem ker_iff [Base X d] [Fintype V] {W : Type} {g g'} {f : Matrix V W X.A} (m : Pure X g' f) {v : V → X.A} (deg : ∀ p, v p ∈ X.deg g) :
    (∀ α, 𝒜.π α ∘ v ∈ 𝒜.ker f α) ↔ v ᵥ* f = 0 := by
  simp only [Submodule.mem_comap, vecMulLinear_apply, ← Chart.vecMul, Submodule.mem_bot]
  exact ⟨fun z => funext fun w => 𝒜.eq_zero (m.vecMul deg w) fun α => congrFun (z α) w, fun z α => by simp [z]⟩

namespace Frame
variable (F : Frame X d) (g : X.G)

def coord : (V → X.A) →ₗ[k] V × F.V g → k := .pi fun p => F.cov g p.2 ∘ₗ .proj p.1

def form : (V × F.V g → k) →ₗ[k] V → X.A := .pi fun p => Fintype.linearCombination k (F.vec g) ∘ₗ .funLeft k k (p, ·)

variable {V : I → Type} {u : I → ℕ} {g : I → X.G} (s : ShortDeg u g)
include s

end Frame
end

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X) {n : I → ℕ+} {V W : I → Type}

instance (u : I → ℕ) (g : X.G) : CardHasFewDigits u fun i => S.F.V (u i • g) := S.F.cardHasFewDigits_of_shortDeg (.smul .refl g)

variable (n) in
def ExactFamilyAt (K : ∀ i, S.𝒜.Sub (V i)) (a : X.G) (p : ℕ) : Prop := ∀ ⦃J : Type⦄ (φ : J → I),
  KoszulExactOn (fun i j => (S.x.val j ^ (n (φ i) : ℕ)) ^ p) fun q v => Digits₁ (n <| φ ·) v ∧ ∀ i, v i ∈ sec (K (φ i)) ((n (φ i) : ℕ) • (a + q • p • S.x.deg))

variable {S} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {K : ∀ i, S.𝒜.Sub (V i)} {a : X.G} {p : ℕ}

section
variable {V : Type} {K : S.𝒜.Sub V} {n q : ℕ} {c : Finset S.σ × V → X.A}

theorem smul_mem_sec {v g g' l r} (h : v ∈ sec K g) (m : r ∈ X.deg g') (eq : g' + g = l := by module) : r • v ∈ sec K l :=
  mem_sec.2 ⟨fun p => X.mul_mem m ((mem_sec.1 h).1 p) eq, fun α => by convert Submodule.smul_mem _ (S.π α r) ((mem_sec.1 h).2 α); ext; simp⟩

end

variable (S) in
structure Positive {V : ℕ+ → Type} (E : ∀ n, S.𝒜.Sub (V n)) (a : X.G) : Prop where
  bundle : IsBundle (fun n => n) E
  exact (m p : ℕ) : S.ExactFamilyAt (fun n => n) E (a + m • S.x.deg) p

variable {V : ℕ+ → Type} [∀ n, Fintype (V n)] [CardHasFewDigits (fun n : ℕ+ => n) V] {E : ∀ n, S.𝒜.Sub (V n)} (h : S.Positive E a)
include h

theorem Positive.lower {m : ℕ} (l : Fintype.card S.σ ≤ m) {v} (hv : Digits₁ (n ·) v) (mem : ∀ i, v i ∈ sec (E (n i)) ((n i : ℕ) • (a + (m + 1) • S.x.deg))) :
    ∃ y : S.σ → _, (∀ j, Digits₁ (n ·) (y j) ∧ ∀ i, y j i ∈ sec (E (n i)) ((n i : ℕ) • (a + m • S.x.deg))) ∧
      ∀ i w, v i w = ∑ j, Koszul.sign j univ * S.x.val j ^ (n i : ℕ) * y j i w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨y, p, eq⟩ := (h.exact (m + 1) 1 n).top (fun _ => ⟨.zero, fun _ => zero_mem _⟩) ⟨hv, fun i => by convert mem i using 3; module⟩
  refine ⟨y, fun j => (p j).imp_right fun p i => ?_, by simpa using eq⟩
  obtain ⟨r, e⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  convert p i using 3; rw [e, Nat.add_sub_cancel]; module

theorem Positive.generated : ∃ (U : ℕ+ → Type) (_ : ∀ n, Fintype (U n)) (_ : CardHasFewDigits (fun n : ℕ+ => n) U) (f : ∀ n, Matrix (U n) (V n) X.A), Digits₂ (fun n : ℕ+ => n) f ∧
    (∀ n p, f n p ∈ sec (E n) ((n : ℕ) • (a + Fintype.card S.σ • S.x.deg))) ∧ ∀ α, Covers (fun n : ℕ+ => n) (fun n => S.𝒜.lin α (f n)) (fun _ => .univ) (E · α) := by
  obtain ⟨c, l, f, maps, split, range⟩ := ((eventually_ge_atTop (Fintype.card S.σ)).and (h.bundle.eventually_range (.smul .refl a))).exists
  refine Nat.decreasingInduction' (P := fun c => ∃ (U : ℕ+ → Type) (_ : ∀ n, Fintype (U n)) (_ : CardHasFewDigits (fun n : ℕ+ => n) U) (f : ∀ n, Matrix (U n) (V n) X.A), Digits₂ _ f ∧
    (∀ n p, f n p ∈ sec (E n) ((n : ℕ) • (a + c • S.x.deg))) ∧ ∀ α, Covers (fun n : ℕ+ => n) (fun n => S.𝒜.lin α (f n)) (fun _ => .univ) (E · α))
    (fun c _ l ⟨U, _, _, f, hf, mem, cover⟩ => ?_) l ⟨_, _, inferInstance, f, maps.1, fun n p => ?_, fun α J φ y hy m => ?_⟩
  · obtain ⟨y, p, eq⟩ := h.lower (I := Σ n, U n) l (hf.row _ Sigma.snd) fun _ => mem ..
    refine ⟨(S.σ × U ·), inferInstance, inferInstance, fun n => .of fun q => y q.1 ⟨n, q.2⟩,
      .blocks (fun j => .of_rows (a := fun n q => y j ⟨n, q⟩) (p j).1) fun _ q w => ⟨q.1, q.2, w, rfl⟩, fun n q => (p q.1).2 ⟨n, q.2⟩, fun α J φ z hz m => ?_⟩
    obtain ⟨x, hx, e⟩ := cover α φ hz m
    refine ⟨fun j q => S.π α (Koszul.sign q.1 univ * S.x.val q.1 ^ (φ j : ℕ)) * x j q.2, .of fun _ q =>
      (((Digits.finite (fun j => (Koszul.sign j univ : X.A)) (q · |>.1)).mul (.powers _ _ .refl)).map _).mul (hx.seq ..), fun j => ⟨trivial, .trans (funext fun w => ?_) (e j).2⟩⟩
    simp only [vecMulLinear_apply, vecMul, dotProduct, map_apply, of_apply, fun q => eq ⟨φ j, q⟩, Fintype.sum_prod_type_right, map_sum, mul_sum, map_mul]
    congr! 2; ring
  · classical exact mem_sec.2 ⟨smul_add (n : ℕ) a _ ▸ maps.2 n p, fun α => range n ▸ ⟨Pi.single p 1, single_one_vecMul ..⟩⟩
  · obtain ⟨s, tidy, e⟩ := split α
    exact ⟨_, tidy φ hy, fun j => have ⟨v, q⟩ := (congrFun (range _) α).ge (m j); ⟨trivial, by simpa only [q] using e _ v⟩⟩

end Setup
end Arakelov.Digit
