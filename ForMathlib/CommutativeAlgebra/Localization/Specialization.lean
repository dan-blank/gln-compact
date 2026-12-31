import ForMathlib.Polynomial.Multivariate.Descent

open MvPolynomial

def SpecializesOver (R : Type*) {K L σ : Type*} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] (x : σ → K) (y : σ → L) : Prop :=
  ∀ q : MvPolynomial σ R, aeval x q = 0 → aeval y q = 0

namespace SpecializesOver

variable {R K L M σ τ : Type*} [CommRing R] [CommRing K] [CommRing L] [CommRing M]
  [Algebra R K] [Algebra R L] [Algebra R M] {x : σ → K} {y : σ → L} {z : σ → M}

theorem refl (x : σ → K) : SpecializesOver R x x := fun _ hq => hq

theorem trans (hxy : SpecializesOver R x y) (hyz : SpecializesOver R y z) :
    SpecializesOver R x z := fun q hq => hyz q (hxy q hq)

theorem comp (hxy : SpecializesOver R x y) (e : τ → σ) : SpecializesOver R (x ∘ e) (y ∘ e) := by
  intro q
  simpa only [aeval_rename] using hxy (rename e q)

theorem of_injective (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) :
    SpecializesOver R (f ∘ x) x := by
  intro q hq
  rwa [Function.comp_def, ← comp_aeval_apply, map_eq_zero_iff f hf] at hq

theorem restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S K] [Algebra S L]
    [IsScalarTower S R K] [IsScalarTower S R L] (hxy : SpecializesOver R x y) :
    SpecializesOver S x y := by
  intro q
  simpa only [aeval_map_algebraMap] using hxy (map (algebraMap S R) q)

end SpecializesOver
