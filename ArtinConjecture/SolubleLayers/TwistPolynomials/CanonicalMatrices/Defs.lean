import ArtinConjecture.SolubleLayers.TwistPolynomials.Setting
import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Hypotheses

noncomputable section

namespace ArtinSoluble.G.Can
open R Iwasawa Charts

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : Type} [CommRing A]

variable (D) in
structure Case where
  L : D.Layer
  Q : Finset D.Probe
  safe : L.Safe
  splits : L.Splits Q

variable (D A) in
abbrev Ker : Type := Bool → ∀ L : D.Layer, Matrix (D.Probe × L.Gal) (D.Probe × L.Gal) A

structure Shape (G : Ker D A) (L : D.Layer) (Q : Finset D.Probe) : Prop where
  skew : ∀ t, IsSkew (fun z : L.Places Q => (z.1, L.cGal z.2)) (L.on Q (G t L))
  inv : ∀ t, ∀ q ∈ Q, ∀ q' ∈ Q, ∀ h g g' : L.Gal, G t L (q, h * g) (q', h * g') = G t L (q, g) (q', g')
  push : ∀ t (L' : D.Layer) (h : L ≤ L'), ∀ q ∈ Q, ∀ q' ∈ Q, ∀ (g : L.Gal) (k : L'.Gal),
    G t L' (q, Setting.Layer.res h g) (q', k) = ∑ g' with Setting.Layer.res h g' = k, G t L (q, g) (q', g')
  rank : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a a' : ι → L.Places Q),
    L.r < Fintype.card ι → ((L.on Q (G false L) - L.on Q (G true L)).submatrix a a').det = 0

def Rational (F : Set A) (G : Ker D A) (L : D.Layer) (Q : Finset D.Probe) : Prop :=
  ∀ t (z w : L.Places Q) (c d : Q), letI g := L.block Q (G false L) 1; letI M := L.on Q (G t L)
    (M z w + M w z) * (g z.1 c * g w.1 c) ∈ F ∧ (M z w - M w z) * (g z.1 c * g w.1 d * g c d) ∈ F

variable (C : Ctx D)

def big : Filter C.UnitValuedFunctions := .generate {U | ∃ (χ₀ : C.UnitValuedFunctions) (P : Finset D.Probe), C.Nice D.K χ₀ (fun q : D.Probe => q.w) ∧
  U = {χ | C.Nice D.K χ (fun q : D.Probe => q.w) ∧ C.Dominates D.K (Setting.primesUnderProbes P) χ χ₀}}

abbrev layerTwistPolynomial (χ : C.UnitValuedFunctions) (L : D.Layer) (Q : Finset D.Probe) : Bool → Finset (L.Places Q) → C.Ω :=
  C.P L.U C.inc χ fun z : L.Places Q => (L.marked z.1 z.2).w

abbrev groundTwistPolynomial (χ : C.UnitValuedFunctions) (Q : Finset D.Probe) : Bool → Finset Q → C.Ω := C.P D.K C.inc χ fun q : Q => q.1.w

structure Solves (χ : C.UnitValuedFunctions) (G : Ker D C.Ω) (L : D.Layer) (Q : Finset D.Probe) : Prop extends Shape G L Q where
  poly : ∀ t, pminor (L.on Q (G t L)) = layerTwistPolynomial C χ L Q t
  base : ∀ t, pminor (L.block Q (G t L) 1) = groundTwistPolynomial C χ Q t

def HasExp (χ : C.UnitValuedFunctions) (m : ℕ) (G : Ker D C.Ω) (L : D.Layer) (Q : Finset D.Probe) : Prop :=
  L.Abelian → ∀ t b (η : L.Gal →* C.Oˣ) (k : ℕ), (∀ g, η g ^ p ^ k = 1) →
    ∀ ν : C.UnitValuedFunctions, (∀ g : D.GK, ν g = η (L.toGal g) ^ m * D.branch C.O b g) →
    pminor (L.block Q (G t L) fun g => C.inc (η g) * (L.branchGal b g : ℤ)) = groundTwistPolynomial C (χ * ν) Q t

variable (X : Slice D) (S₀ : Set (Place p)) [IsFiniteZpModule p (D.T S₀)]

end ArtinSoluble.G.Can
