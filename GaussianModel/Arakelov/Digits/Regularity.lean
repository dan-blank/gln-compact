import GaussianModel.Arakelov.Digits.Subbundles
import GaussianModel.Arakelov.Digits.CechLocalCohomology

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
variable {k R R' Γ Γ' I σ : Type} [CommRing k] [CommRing R] [CommRing R'] [AddCommGroup Γ] [AddCommGroup Γ'] [LinearOrder σ] {X : Variety k} [X.Projective] {n : I → ℕ+} {U V W Z : I → Type}

theorem d_map {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R' N] {s : σ → R} {s' : σ → R'} (f : M →+ N) (h : ∀ j v, f (s j • v) = s' j • f v) (c T) :
    f (Koszul.d s c T) = Koszul.d s' (f <| c ·) T := by simp [Koszul.d_apply, h]

def KoszulExactOn (s : I → σ → R) (P : ℕ → (∀ i, V i → R) → Prop) : Prop := ∀ c : ∀ i, V i → Finset σ → R, (∀ T, P #T (c · · T)) → (∀ i v, Koszul.d (s i) (c i v) = 0) →
  ∃ b : ∀ i, V i → Finset σ → R, (∀ T, P #T (b · · T)) ∧ ∀ i v, Koszul.d (s i) (b i v) = c i v

abbrev plain (x : σ → R) (h : Γ) : Cover R Γ σ := {x, h}

theorem Cover.Good.retract {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R' N] {x : σ → R} {x' : σ → R'} {K : Γ → AddSubgroup M}
    {L : Γ' → AddSubgroup N} {h g h' g'} (good : (plain x' h').Good L g') (f : M →+ N) (r : N →+ M) (hf : ∀ j v, f (x j • v) = x' j • f v) (hr : ∀ j v, r (x' j • v) = x j • r v)
    (mf : ∀ m : ℕ, ∀ v ∈ K (g + m • h), f v ∈ L (g' + m • h') ∧ r (f v) = v) (mr : ∀ m : ℕ, ∀ v ∈ L (g' + m • h'), r v ∈ K (g + m • h)) : (plain x h).Good K g := by
  intro m c hc _ z
  have pf (m : ℕ) (j v) : f (x j ^ m • v) = x' j ^ m • f v := by induction m <;> simp [pow_succ', mul_smul, *]
  have pr (m : ℕ) (j v) : r (x' j ^ m • v) = x j ^ m • r v := by induction m <;> simp [pow_succ', mul_smul, *]
  replace mf (T : Finset σ) := mf (#T * m) (c T) (by simpa [mul_smul] using hc T)
  obtain ⟨n, b, hb, e⟩ := good m (f <| c ·) (fun T => by simpa [mul_smul] using (mf T).1) (by simp) (funext fun T => (d_map f (pf m) c T).symm.trans (by rw [z]; simp))
  refine ⟨n, (r <| b ·), fun T => by simpa [mul_smul] using mr (#T * (m + n)) _ (by simpa [mul_smul] using hb T), funext fun T => ?_⟩
  have (S : Finset σ) (v) : r ((∏ j ∈ S, x' j) ^ n • v) = (∏ j ∈ S, x j) ^ n • r v := by induction S using Finset.induction_on <;> simp [mul_pow, mul_smul, *]
  exact (d_map r (pr _) b T).symm.trans (by rw [e]; simp [raise_apply, this, mf])

variable (X n Z) in
structure Coef where
  obj (V : I → Type) : X.G → AddSubgroup (∀ i, Z i × V i → X.A)
  pure {V g f} : f ∈ obj V g → ∀ i p, f i p ∈ X.deg ((n i : ℕ) • g)
  mul {V W : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {g e f} {m : ∀ i, Matrix (V i) (W i) X.A} :
    f ∈ obj V g → Maps X n (fun i => (n i : ℕ) • e) m → (fun i p => ((f i ⟨p.1, ·⟩) ᵥ* m i) p.2) ∈ obj W (g + e)

variable [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) W] (x : X.System σ)

def times (m : ∀ i, Matrix (V i) (W i) R) : (∀ i, Z i × V i → R) →ₗ[I → R] ∀ i, Z i × W i → R :=
  ⟨⟨fun f i p => ((f i ⟨p.1, ·⟩) ᵥ* m i) p.2, fun _ _ => funext₂ fun _ _ => add_dotProduct ..⟩, fun c _ => funext₂ fun i _ => smul_dotProduct (c i) ..⟩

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
