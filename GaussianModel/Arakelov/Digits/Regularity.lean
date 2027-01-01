import GaussianModel.Arakelov.Digits.Subbundles
import GaussianModel.Arakelov.Digits.CechLocalCohomology

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
variable {k R R' Γ Γ' I σ : Type} [CommRing k] [CommRing R] [CommRing R'] [AddCommGroup Γ] [AddCommGroup Γ'] [LinearOrder σ] {X : Variety k} [X.Projective] {n : I → ℕ+} {U V W Z : I → Type}

def KoszulExactOn (s : I → σ → R) (P : ℕ → (∀ i, V i → R) → Prop) : Prop := ∀ c : ∀ i, V i → Finset σ → R, (∀ T, P #T (c · · T)) → (∀ i v, Koszul.d (s i) (c i v) = 0) →
  ∃ b : ∀ i, V i → Finset σ → R, (∀ T, P #T (b · · T)) ∧ ∀ i v, Koszul.d (s i) (b i v) = c i v

abbrev plain (x : σ → R) (h : Γ) : Cover R Γ σ := {x, h}

variable (X n Z) in
structure Coef where
  obj (V : I → Type) : X.G → AddSubgroup (∀ i, Z i × V i → X.A)
  pure {V g f} : f ∈ obj V g → ∀ i p, f i p ∈ X.deg ((n i : ℕ) • g)
  mul {V W : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {g e f} {m : ∀ i, Matrix (V i) (W i) X.A} :
    f ∈ obj V g → Maps X n (fun i => (n i : ℕ) • e) m → (fun i p => ((f i ⟨p.1, ·⟩) ᵥ* m i) p.2) ∈ obj W (g + e)

variable [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) W] (x : X.System σ)

variable (n) in
abbrev cover := plain (fun j i => x.val j ^ (n i : ℕ)) x.deg

variable (n) in
structure Inverses (c : ℕ) (e : X.G) (f : ∀ i, Matrix (V i) (W i) X.A) : Prop where
  maps : Maps X n (fun i => (n i : ℕ) • e) f
  out (j) : ∃ H : ∀ i, Matrix (W i) (V i) X.A, Maps X n (fun i => (n i : ℕ) • (c • x.deg - e)) H ∧ ∀ i, f i * H i * f i = x.val j ^ (c * n i) • f i

variable {x} {c m : ℕ} {e a : X.G} {f : ∀ i, Matrix (V i) (W i) X.A} {𝒜 : Atlas X x.deg}

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem Maps.scalar [∀ i, DecidableEq (V i)] {r g} (h : Digits (n ·) r) (m : ∀ i, r i ∈ X.deg (g i)) : Maps X n g fun i => r i • (1 : Matrix (V i) (V i) X.A) :=
  ⟨.smul .one h, fun i v w => by by_cases v = w <;> simp [*]⟩

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem Maps.one [∀ i, DecidableEq (V i)] : Maps X n (fun _ => 0) fun i => (1 : Matrix (V i) (V i) X.A) := by simpa using Maps.scalar (.const 1) fun _ => X.one_mem

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) W] in
theorem Maps.submatrix {g} (h : Maps X n g f) (v : ∀ i, U i → V i) (w : ∀ i, Z i → W i) : Maps X n g fun i => (f i).submatrix (v i) (w i) := ⟨h.1.submatrix .., fun i _ _ => h.2 i ..⟩

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) W] in
theorem Maps.sub {g f'} (h : Maps X n g f) (k : Maps X n g f') : Maps X n g fun i => f i - f' i := ⟨h.1.sub k.1, fun i _ _ => sub_mem (h.2 i ..) (k.2 i ..)⟩

variable [Fintype σ]

omit [LinearOrder σ] in
theorem Splits.inverses (s : Splits n 𝒜 f) (m : Maps X n (fun i => (n i : ℕ) • e) f) (irr : ∀ j, x.val j ∈ X.irr.radical) : ∀ᶠ c in atTop, Inverses n x c e f :=
  (eventually_all.2 fun j => s.eventually m (.smul .refl e) (irr j) (x.mem j)).mono fun _ h => ⟨m, by simpa only [smul_sub]⟩

end Arakelov.Digit
