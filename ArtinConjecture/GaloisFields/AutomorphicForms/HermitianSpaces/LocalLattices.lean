import ArtinConjecture.GaloisFields.AutomorphicForms.HermitianSpaces.Defs
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain ArtinSoluble.Z.K
open scoped Classical
namespace ArtinGalois.T.Loc

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] (X : CMTypeData k p) (w : HeightOneSpectrum (𝓞 k))
  (m : Type) [Fintype m] [DecidableEq m]

abbrev LL : Type := Submodule (w.adicCompletionIntegers k) (m → w.adicCompletion k)

def std : LL w m := Submodule.span _ {y | ∀ i, y i ∈ w.adicCompletionIntegers k}

def loc (x : m → k) : m → w.adicCompletion k := fun i => algebraMap k (w.adicCompletion k) (x i)

def glob (𝔞 : LL w m) : Submodule (𝓞 k) (m → k) := Submodule.span (𝓞 k)
  {x | (∀ u : HeightOneSpectrum (𝓞 k), u ≠ w → ∀ i, algebraMap k (u.adicCompletion k) (x i) ∈ u.adicCompletionIntegers k) ∧
    loc w m x ∈ 𝔞}

def AboveP : Prop := ((p : ℕ) : 𝓞 k) ∈ w.asIdeal

def latticeVolumeNorm (𝔞 : LL w m) : ℝ :=
  (((std w m).toAddSubgroup.relIndex 𝔞.toAddSubgroup : ℝ) / (𝔞.toAddSubgroup.relIndex (std w m).toAddSubgroup : ℝ)) ^
    (((X.Φ.filter fun σ => Induces X.ι σ w).card : ℝ) / ((Finset.univ.filter fun σ : k →+* ℂ => Induces X.ι σ w).card : ℝ))

def IsRegFn (𝔞 𝔞' : LL w m) (f : (m → w.adicCompletion k) → ℂ) : Prop :=
  (∀ y, y ∉ 𝔞' → f y = 0) ∧ (∀ y, ∀ a ∈ 𝔞, f (y + a) = f y) ∧
  if AboveP (p := p) w then
    ∃ c : Chart X.ι (ArtinGalois.T.cLat m X (glob w m 𝔞)), (∀ x ∈ glob w m 𝔞', emb (n := m) X.Φ x ∈ c.tube) ∧
      ∃ G, c.IsFn G ∧ ∀ x ∈ glob w m 𝔞', f (loc w m x) = G (emb (n := m) X.Φ x)
  else ∀ y, ‖X.ι (f y)‖ ≤ 1

def Stage (𝔞 𝔞' : LL w m) : Set ((m → w.adicCompletion k) → ℂ) :=
  {φ | ∃ c : ℂ, ‖X.ι c‖ = latticeVolumeNorm X w m 𝔞' ∧ IsRegFn X w m 𝔞 𝔞' fun y => φ y / c}

def move (γ : GL m (w.adicCompletion k)) (𝔞 : LL w m) : LL w m :=
  𝔞.map ((Matrix.toLin' γ.1).restrictScalars (w.adicCompletionIntegers k))

end ArtinGalois.T.Loc
