import ArtinConjecture.SolubleLayers.ZetaCocycles.BoundaryPointsComparison.Tori
import ArtinConjecture.SolubleLayers.ZetaCocycles.BoundaryPointsComparison.ContinuousPoints
import ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori

noncomputable section

namespace ArtinSoluble.Z

open Filter Topology ArtinSoluble.D ZetaCocycleBoundary
open PadicHodge (Qp)
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝒞 : Coeffs B} {F : Flip B} {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer}
  {T : Set (Place p)}

variable (𝒞 F Y) in
structure ImportsD where
  fits : F.Fits D
  k : GQ → Finset ℤ
  k_le : ∀ t g, ∀ i ∈ k g, |i| ≤ Y.vert.k t
  A : D.TotallyRealLayer → Type
  [ring : ∀ L, CommRing (A L)]
  X : ∀ L : D.TotallyRealLayer, Family B L.K (A L)
  level : ∀ L, (X L).S₀ = pPlaces p ∪ D.R
  Θ : ∀ L, Flipped (X L) 𝒞 F k
  β : ∀ L, (Θ L).Boundary
  j : ∀ L, A L →+* Y.𝕋W
  step : ∀ L L' : D.TotallyRealLayer, L.Abelian L' → ∃ i, j L' = (j L).comp i ∧ (X L).OnOpen (X L') i Form.IsBC
  e : D.TotallyRealLayer → ℕ → Y.𝕋
  j_e : ∀ L i, j L ((Θ L).e i) = algebraMap _ _ (e L i)
  e_null : ∀ L (n : ℕ), ∀ᶠ i in atTop, e L i ∈ IsLocalRing.maximalIdeal Y.𝕋 ^ n
  z : D.TotallyRealLayer → ℕ → Y.𝕋ˣ
  j_z : ∀ L n, j L ((β L).z n) = algebraMap Y.𝕋 _ (z L n)
  H : D.TotallyRealLayer → Place p → Polynomial Y.𝕋
  j_H : ∀ L, ∀ w ∉ (X L).S₀, ((X L).H w).map (j L) = (H L w).map (algebraMap _ _)
  consts : ∀ L b c, (X L).IsConst 𝒞 b c →
    c ∈ Subring.closure (Set.range 𝒞.bd.j ∪ Set.range fun a : Y.O => algebraMap (Qp p) 𝒞.C (algebraMap _ _ a))
  lin : ∀ y : Y.𝕋 →ₗ[Y.O] Qp p, Cont y →
    ∃ y' : Y.𝕋W → 𝒞.C, (∀ a, y' (algebraMap _ _ a) = algebraMap _ _ (y a)) ∧ ∀ L, (X L).IsLin 𝒞 fun a => y' (j L a)
  hom : ∀ (R : Type) [NormedCommRing R] [NormedAlgebra 𝒞.C R] [Module.Finite 𝒞.C R] (x : Y.𝕋 →+* R), Cont x →
    (∀ a : Y.O, x (algebraMap _ _ a) = algebraMap 𝒞.C R (algebraMap (Qp p) _ (algebraMap _ _ a))) →
    ∃ y : Y.𝕋W →+* R, x = y.comp (algebraMap _ _) ∧ ∀ L, (X L).IsLin 𝒞 (y.comp (j L))

attribute [instance] ImportsD.ring

namespace ImportsD

variable (I : ImportsD 𝒞 F Y) (e₀ : ℕ)

@[reducible] def zeta : Zeta Y 𝒞.C where
  bd := 𝒞.bd
  τ₀ := 0
  e := I.e
  e_null := I.e_null
  H := I.H
  θ L t S i := (I.Θ L).θ i (F.tau t.val) S
  θB L l S i := (I.β L).θ i (ell l) S
  z := I.z
  b L := (I.β L).b
  const L χ := (I.β L).const (Classical.epsilon fun ψ : Twist L.K => ∀ w ∈ pPlaces p, ∀ g : L.G, ↑g ∈ w.D → ψ g = χ g)
  e₀ := e₀

variable (𝒯 : Torus Y L) {t : ZMod D.f}

end ImportsD

end ArtinSoluble.Z
