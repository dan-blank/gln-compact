import AutomorphicForms.UnramifiedPlaces.BasedRings.WithPoints.FibreMaps
import AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.SymmetricGroup
import AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.Alternant
set_option autoImplicit false
open Filter Topology MonoidAlgebra
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
def deep : ∀ n, Filter (WeightLattice n)
  | 0 => ⊤
  | n + 1 => ((deep n).curry atTop).map fun p : WeightLattice n × ℤ => Fin.cons p.2 p.1
abbrev CoordinatePermutations (n : ℕ) := Equiv.Perm (Fin n)
def e1 (i : Fin n) : WeightLattice n := Pi.single i 1
def sh {M : Type} [AddCommGroup M] (f : WeightLaurentPolynomials n) (F : WeightLattice n → M) (a : WeightLattice n) : M := ∑ ν ∈ f.coeff.support, f.coeff ν • F (a + ν)
def ev (g : Fin n → Circle) : WeightLaurentPolynomials n →+* ℂ := tr.comp (pu g)
structure Br where
  A : Type
  [cr : CommRing A]
  s : A →+* A
  E : Type
  b : Module.Basis E ℤ A
  o : E
  one : b o = 1
  pos : ∀ u v w, 0 ≤ b.repr (b u * b v) w
  du : ∀ u, ∃ v, s (b u) = b v
  ort : ∀ u v, b.repr (b u * s (b v)) o = if u = v then 1 else 0
  d : A →+* ℤ
  dp : ∀ u, 0 < d (b u)
  ds : ∀ a, d (s a) = d a
  x : A
  hx : ∃ u, x = b u
  gen : ∀ u, ∃ a c : ℕ, b.repr (x ^ a * s x ^ c) u ≠ 0
  gr : ∀ a c : ℕ, a ≠ c → b.repr (x ^ a * s x ^ c) o = 0
attribute [instance] Br.cr
namespace Br
variable (B : Br)
def ε (v : B.A) : ℤ := B.b.repr v B.o
def ip (v w : B.A) : ℤ := B.ε (v * B.s w)
def IsPt (φ : B.A →+* PointCoefficients) (α : Fin n → Circle) : Prop := φ B.x = ms α ∧ (∀ a, φ (B.s a) = ad (-1) (φ a)) ∧ (∀ u c, 0 ≤ (φ (B.b u)).coeff c) ∧ ∀ a, tr (ad 0 (φ a)) = B.d a
def IsGenericMap₂ (Φ : B.A →+* WeightLaurentPolynomials n) : Prop := Φ B.x = es n 1 ∧ (∀ a, Φ (B.s a) = bar (Φ a)) ∧ (∀ u η, 0 ≤ (Φ (B.b u)).coeff η) ∧ ∀ a, ev 1 (Φ a) = B.d a
def Lev (a : (gl n).R0 →+* B.A) (l : ℕ∞) : Prop := (∀ f, f.1 = es n 1 → a f = B.x) ∧ (∀ f g : (gl n).R0, g.1 = bar f.1 → a g = B.s (a f)) ∧ (∀ f, ev 1 f.1 = B.d (a f)) ∧
  (∀ η, ∑ i, η i ≠ 0 → B.ε (a ((gl n).tr (tm η))) = 0) ∧
  ∀ f : (gl n).R0, (∀ ν, f.1.coeff ν ≠ 0 → ∀ i, ((ν i).natAbs : ℕ∞) ≤ l) → n.factorial * B.ε (a f) = (van n * bar (van n) * f.1).coeff 0
def IsBasisLatticeIndexing (Φ : B.A →+* WeightLaurentPolynomials n) (io : WeightLattice n → B.E) : Prop := ∀ᶠ a in deep n, (Φ (B.b (io a))).coeff a = 1 ∧ (∀ ν, (Φ (B.b (io a))).coeff ν ≠ 0 → toLex ν ≤ toLex a) ∧
  B.x * B.b (io a) = ∑ i, B.b (io (a + e1 i)) ∧ B.s B.x * B.b (io a) = ∑ i, B.b (io (a - e1 i))
def IsShiftCompatible (Ψ : B.A →+* WeightLaurentPolynomials n) (io : WeightLattice n → B.E) : Prop := (∃ Ω ∈ deep n, Set.InjOn io Ω) ∧ ∀ r, ∀ᶠ a in deep n, r * B.b (io a) = sh (Ψ r) (fun a => B.b (io a)) a
structure Lat (n : ℕ) where
  Ψ : B.A →+* WeightLaurentPolynomials n
  gn : B.IsGenericMap₂ Ψ
  io : WeightLattice n → B.E
  hs : B.IsShiftCompatible Ψ io
  W : Subgroup (CoordinatePermutations n)
  h : WeightLaurentPolynomials n
  h0 : h ≠ 0
  j : WeightLaurentPolynomials n →+ WeightLaurentPolynomials n
  hj : ∀ f, van n * j f = ∑ w : W, (w.1.sign : ℤ) • (gl n).act w.1 (h * f)
  val : ∀ᶠ a in deep n, Ψ (B.b (io a)) = j (tm a)
  inv : ∀ r, ∀ w ∈ W, (gl n).act w (Ψ r) = Ψ r
  all : ∀ Φ, B.IsGenericMap₂ Φ → ∃ w : CoordinatePermutations n, ∀ r, Φ r = (gl n).act w (Ψ r)
end Br
structure BasedRingWithPoints (n : ℕ) extends Br where
  Pt : Set ((A →+* PointCoefficients) × (Fin n → Circle))
  pt : ∀ p ∈ Pt, toBr.IsPt p.1 p.2
  nn : ∀ r, (∀ p ∈ Pt, 0 ≤ (tr (p.1 r)).re) → 0 ≤ b.repr r o
  om : ∀ (r r' : A) (c : ℝ), r ≠ 0 → c < 1 → (∀ p ∈ Pt, ‖tr (p.1 r') - (∏ i, p.2 i : Circle) * tr (p.1 r)‖ ≤ c) →
    ∃ u v w, b.repr r v ≠ 0 ∧ b.repr r' w ≠ 0 ∧ b.repr (b w * s (b v)) u ≠ 0 ∧ ∀ p ∈ Pt, p.1 (b u) = of ℤ Circle (∏ i, p.2 i)
structure Rho (D : BasedRingWithPoints n) (L : D.Lat n) where
  ρ : WeightLaurentPolynomials n →+ ℝ
  dom : ∀ r, (∀ p ∈ D.Pt, 0 ≤ (tr (p.1 r)).re) → ρ (L.Ψ r) ≤ D.ε r
  sym : ∀ f, ρ (bar f) = ρ f
  lb : ∃ c > 0, ∀ f ≠ 0, c ≤ ρ (f * bar f)
  u : L.W → WeightLattice n → ℝ
  u1 : u 1 = Pi.single 0 1
  u0 : ∀ w, Tendsto (u w) cofinite (𝓝 0)
  gram : ∀ a c, ρ (L.j (tm a) * bar (L.j (tm c))) = ∑ w : L.W, u w (a - c ∘ w.1.symm)
  int : (∀ a, ∃ k : ℤ, ρ (L.j (tm a)) = k) → L.h ∣ van n
  fin : ∀ g, van n = g * L.h → ∀ f, Nat.card L.W * ρ f = (g * bar g * f).coeff 0
  hw : ∀ w ∈ L.W, (gl n).act w (L.h * bar L.h) = L.h * bar L.h
def DeepChamber (σ : CoordinatePermutations n) (g : ℤ) : Set (WeightLattice n) := {a | ∀ i j, i < j → a (σ j) + g ≤ a (σ i)}
def bx (z : WeightLattice n) (r : ℕ) : Set (WeightLattice n) := {a | ∀ i, |a i - z i| ≤ r}
namespace Br.Lat
variable {B : Br} (L : B.Lat n)
def BlockWeights₅ : Set (WeightLattice n) := {a | ∃ u, L.Ψ (B.b u) = L.j (tm a) ∨ L.Ψ (B.b u) = -L.j (tm a)}
def OmegaCondition : Prop := ∃ ω, ω * B.s ω = 1 ∧ (∀ u, ∃ v, ω * B.b u = B.b v) ∧ L.Ψ ω = tm 1
def DensityCondition : Prop := ∃ δ, L.Ψ δ ≠ 0 ∧ ∀ φ (α : Fin n → Circle), B.IsPt φ α → tr (φ δ) ≠ 0 → ∃ w : CoordinatePermutations n, ∀ r, tr (φ r) = ev (α ∘ w) (L.Ψ r)
def Big (σ : CoordinatePermutations n) : Prop := ∀ (r : ℕ) (g : ℤ), ∃ z, bx z r ⊆ L.BlockWeights₅ ∩ DeepChamber σ g
end Br.Lat
def NoRel (α : Fin n → Circle) (h : ℕ) : Prop := ∀ κ : WeightLattice n, κ ≠ 0 → ∑ i, κ i = 0 → (∀ i, |κ i| ≤ h) → mon α κ ≠ 1
def Rho.RegularWeights₂ {D : BasedRingWithPoints n} {L : D.Lat n} (R : Rho D L) : Set (WeightLattice n) := {a | ∃ r, L.Ψ r = L.j (tm a) ∧ R.ρ (L.Ψ (r * D.s r)) = D.ip r r}
def BasedRingDeepChamberStatement : Prop := ∀ n, (deep n).NeBot ∧ (∀ c, Tendsto (· + c) (deep n) (deep n)) ∧ (∀ g, DeepChamber 1 g ∈ deep n) ∧
  ∀ {T : Type} (f : WeightLattice n → T), (∀ᶠ a in deep n, ∀ i, f (a + e1 i) = f a) → ∃ t, ∀ᶠ a in deep n, f a = t
def BasedRingLatticeTheorem₂ : Prop := ∀ n (B : Br) (Φ : B.A →+* WeightLaurentPolynomials n), B.IsGenericMap₂ Φ → ∃ io, B.IsBasisLatticeIndexing Φ io
def BasedRingPsiStatement : Prop := ∀ n (B : Br) (Φ : B.A →+* WeightLaurentPolynomials n) io, B.IsGenericMap₂ Φ → B.IsBasisLatticeIndexing Φ io → ∃ Ψ, B.IsGenericMap₂ Ψ ∧ B.IsShiftCompatible Ψ io
def BasedRingSubStatement : Prop := ∀ n (B : Br) (Φ : B.A →+* WeightLaurentPolynomials (n + 1)) io, B.IsGenericMap₂ Φ → B.IsBasisLatticeIndexing Φ io →
  ∀ᶠ a in deep n, ∀ c : ℝ, 1 < c → ∀ᶠ m : ℕ in atTop, (B.d (B.b (io (Fin.cons m a))) : ℝ) ≤ c ^ m
def GG : Prop := ∀ n (B : Br) (Φ : B.A →+* WeightLaurentPolynomials n), B.IsGenericMap₂ Φ → (∀ Φ', B.IsGenericMap₂ Φ' → ∃ w : CoordinatePermutations n, ∀ r, Φ' r = (gl n).act w (Φ r)) ∧ ∀ k, ∃ r r', Φ r ≠ 0 ∧ Φ r * es n k = Φ r'
def BasedRingLatticeStatement : Prop := ∀ n (B : Br) (Φ : B.A →+* WeightLaurentPolynomials n), B.IsGenericMap₂ Φ → Nonempty (B.Lat n)
def BasedRingFirstStatement : Prop := ∀ n (B : Br) (U : Ultrafilter ℕ) (φ : ℕ → B.A →+* PointCoefficients) (α : ℕ → Fin n → Circle), (∀ k, B.IsPt (φ k) (α k)) → (∀ h, ∀ᶠ k in U, NoRel (α k) h) →
  ∃ Φ, B.IsGenericMap₂ Φ ∧ ∀ r, ∀ᶠ k in U, φ k r = pu (α k) (Φ r)
def BasedRingDensityStatement : Prop := ∀ n (B : Br) (L : B.Lat n), L.DensityCondition
def BasedRingOmegaStatement : Prop := ∀ n (D : BasedRingWithPoints n) (L : D.Lat n), L.DensityCondition → L.OmegaCondition
def BasedRingRhoStatement : Prop := ∀ n (D : BasedRingWithPoints n) (L : D.Lat n), L.DensityCondition → Nonempty (Rho D L)
def BasedRingSecondStatement : Prop := ∀ n (D : BasedRingWithPoints n) (L : D.Lat n) (_ : Rho D L), L.OmegaCondition → ∀ σ, L.Big σ → ∃ g, DeepChamber σ g ⊆ L.BlockWeights₅
def BasedRingWallCase : Prop := ∀ n (D : BasedRingWithPoints n) (L : D.Lat n) (_ : Rho D L), L.OmegaCondition → ∀ σ g, DeepChamber σ g ⊆ L.BlockWeights₅ → ∀ i k : Fin n, k.1 = i.1 + 1 → L.Big (σ * Equiv.swap i k)
def BasedRingFarCase : Prop := ∀ n (D : BasedRingWithPoints n) (L : D.Lat n) (R : Rho D L), (∀ σ, ∃ g, DeepChamber σ g ⊆ L.BlockWeights₅) → ∃ g, ∀ σ, DeepChamber σ g ⊆ R.RegularWeights₂
def BasedRingHoleCase : Prop := ∀ n (S : Set (WeightLattice n)) g, (∀ σ, DeepChamber σ g ⊆ S) → (∀ a i, a ∈ S → (∀ k ≠ i, a + e1 k ∈ S) → a + e1 i ∈ S) → ∀ a, a ∈ S
end UnramifiedPlaces.BasedRingRigidity
