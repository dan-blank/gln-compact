import ArtinConjecture.GaloisFields.Statements.HermitianSpaces.FiniteHeisenbergModules
import ArtinConjecture.GaloisFields.Statements.FundamentalClass.CohomologyShortVectors
import ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.ThetaOnClasses
import ArtinConjecture.GaloisFields.AutomorphicForms.HermitianSpaces.LocalLattices
import ArtinConjecture.GaloisFields.GaloisCohomology.GroupCochains.TateDefs
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain TensorProduct Filter Topology ArtinSoluble.Z.K
open scoped Classical
namespace ArtinGalois.CyclicTateCohomology
open ArtinGalois.MiddleSpace (CMConjugation Inert)
open ArtinGalois.HermitianSpaceCohomology (IsConj OverReal)
open ArtinGalois.SmoothComplexQuotients (O)
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] [DecidableEq n] {X : CMTypeData k p}
  {K : Type} [Field K] [NumberField K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι]

def hG (Y : CMConjugation K) (G : Matrix ι ι K) (x y : ι → K) : K := ∑ i, ∑ j, x i * G i j * Y.c (y j)

structure Sp (W : ArtinGalois.T.Herm n X) (Y : CMConjugation K) (ι : Type) [Fintype ι] where
  G : Matrix ι ι K
  herm : ∀ i j, Y.c (G j i) = G i j
  e : (ι → K) ≃ₗ[k] (n → k)
  tr : ∀ x y, W.h (e x) (e y) = Algebra.trace k K (hG Y G x y)
  c_k : ∀ a, Y.c (algebraMap k K a) = algebraMap k K (W.c a)

def Over (w : Pl K) (w₀ : Pl k) : Prop := ∀ x : 𝓞 k, x ∈ w₀.asIdeal ↔ w.valuation K (algebraMap k K x) < 1
variable (X) in
def mix (T : Set (Pl K)) : Set (Pl K) := {w | w ∈ T ∧ ∃ w₀ ∈ X.mixed, Over w w₀}
variable (X ι) in
def IntegralSchwartzFunctions (T : Set (Pl K)) : Set ((ι → K) → ℂ) := {f | (∀ l, ‖X.ι (f l)‖ ≤ 1) ∧ ∃ r : ℤ,
  (∀ l y, (∀ w ∈ T, ∀ i, w.valuation K (y i) ≤ WithZero.exp (-r)) → f (l + y) = f l) ∧
  ∀ l, f l ≠ 0 → ∀ w ∈ T, ∀ i, w.valuation K (l i) ≤ WithZero.exp r}
def SchwartzSpanAtPlaces (T : Set (Pl K)) (Sm : Submodule (O X) ((ι → K) → ℂ)) : Submodule (O X) ((ι → K) → ℂ) :=
  Submodule.span _ {F | ∃ f ∈ IntegralSchwartzFunctions X ι (T \ mix X T), ∃ g ∈ Sm, F = f * g}
namespace Sp
variable {W : ArtinGalois.T.Herm n X} {Y : CMConjugation K} (V : Sp W Y ι)
def Rep (g : (ι → K) → ι → K) (g' : W.U) : Prop := ∀ x, g'.1.1 *ᵥ V.e x = V.e (g x)
def ee (P : Set (Pl K)) (x y : ι → K) : ℂ := psi K (idem P * algebraMap K _ (algebraMap k K W.β * hG Y V.G x y))
def dualAt (w : Pl K) (L : Set (ι → K)) : Set (ι → K) := {x | ∀ y ∈ L, V.ee {w} y x = 1}

structure Red (ζ : K) (q : Inert Y) (L : Set (ι → K)) where
  (F E Ω : Type)
  [field : Field F] [star : StarRing F] [fin : Fintype F] [quad : ArtinSoluble.T.Weil.Quad F]
  [e1 : AddCommGroup E] [e2 : Module F E] [e3 : ArtinSoluble.T.Weil.Herm F E] [e4 : Fintype E]
  [o1 : AddCommGroup Ω] [o2 : Module (O X) Ω]
  ψ : HeisenbergCentralCharacter F (O X)
  H : FiniteHeisenbergModule E Ω ψ
  std : H.Std
  res : ArtinGalois.MiddleSpace.O q →+* F
  res_surj : Function.Surjective res
  res_c : ∀ a b : ArtinGalois.MiddleSpace.O q, (b : K) = Y.c a → res b = Star.star (res a)
  π : (ι → K) → E
  π_add : ∀ x ∈ V.dualAt q.v L, ∀ y ∈ V.dualAt q.v L, π (x + y) = π x + π y
  π_smul : ∀ a : ArtinGalois.MiddleSpace.O q, ∀ x ∈ V.dualAt q.v L, π ((a : K) • x) = res a • π x
  π_surj : ∀ v, ∃ x ∈ V.dualAt q.v L, π x = v
  π_ker : ∀ x ∈ V.dualAt q.v L, π x = 0 ↔ x ∈ L
  chi : ∀ x ∈ V.dualAt q.v L, ∀ y ∈ V.dualAt q.v L,
    (ψ.χ (ArtinSoluble.T.Weil.Herm.form (π x) (π y)) : ℂ) = V.ee {q.v} x ((2 : K)⁻¹ • y)
  z : unitary F
  z_eq : ∀ a : ArtinGalois.MiddleSpace.O q, (a : K) = ζ → res a = z
attribute [instance] Red.field Red.star Red.fin Red.quad Red.e1 Red.e2 Red.e3 Red.e4 Red.o1 Red.o2
def Red.S {V : Sp W Y ι} {ζ : K} {q : Inert Y} {L : Set (ι → K)} (D : V.Red ζ q L) : Representation (O X) (unitary D.F) D.Ω :=
  Classical.epsilon fun S => ∀ t, S t = D.H.lift (ArtinSoluble.T.Weil.scal D.E t)

variable {κ : Type} [LinearOrder κ] (T : Set (Pl K)) (q : κ → Inert Y) (J : Finset κ) (L : Pl K → Set (ι → K))
variable {T q L} {ζ : K} (Sm : Submodule (O X) ((ι → K) → ℂ)) (D : ∀ a, V.Red ζ (q a) (L (q a).v))
variable (T) in
abbrev Mod : Type := SchwartzSpanAtPlaces T Sm ⊗[O X] (⨂[O X] a : J, (D a).Ω) →ₗ[O X] W.ω
variable {V J Sm D} (Θ : V.Mod T J Sm D)
end Sp

end ArtinGalois.CyclicTateCohomology
