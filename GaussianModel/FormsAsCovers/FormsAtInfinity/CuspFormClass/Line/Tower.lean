import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Main
import GaussianModel.FormsAsCovers.NearClass.RealPlaces.LatticeTubes

namespace FormsAsCovers.Infinity.True

open GaussianFoundations.Laurent Filter Topology Grand.Limit FormsAsCovers.Graph Tests Tests.Cox Near Near.Arch
open Near.Copy (whole)
open Near.Line (stages eventually_stages)
open FormsAsCovers.Infinity.Norm (Setup)
open Grand (PolyFun)
open Grand.GradedComplexes (hilbert)
open RamanujanBound (BigLength)

noncomputable section

variable {K X P : Type} [OpField K] {d : ℕ}

variable (K d X) in
def towers [Divisors X] : Filter (Tower K d X) := countableGenerate ((fun u => {T | u ∈ T.space.Convex}) '' {u | IsConvex u})

instance [Divisors X] : CountableInterFilter (towers K X d) := inferInstanceAs (CountableInterFilter (countableGenerate _))

variable [Algebra ℚ K]

abbrev thick [NeZero d] (T : Tower K d X) (H : T.space.Convex) (γ : Tests.Space.under H) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : Sheaves X :=
  thickSheaves R (T.whole.cox H) (T.whole.regular H) γ

def IsExact (ζ : ℕ → Tests.Poly X) (N B : ℝ) (S : Sheaves X) : Prop := ∀ χ, S.IsTest (fun _ => True) 1 χ →
  (∀ M, Tendsto (fun j => S.op (ζ j) χ M) (hyperfilter ℕ) (𝓝 (nearTest S ζ χ M))) ∧ S.IsTest (fun _ => True) B (N • nearTest S ζ χ)

variable [NeZero d] [Divisors X]

variable (d) in
def AtScales (γ Z : X → ℝ) (Q : ℝ → Sheaves X → Prop) : Prop := ∃ H₁ : X → ℝ, IsConvex H₁ ∧ ∀ (K : Type) [OpField K] [Algebra ℚ K], ∀ᶠ T in towers K X d,
  ∀ N ≥ (1 : ℝ), ∀ H : T.space.Convex, H.1 - (H₁ + N • Z) ∈ T.space.Convex →
    ∃ m : γ ∈ Tests.Space.under H, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Q N (thick T H ⟨γ, m⟩ R)

theorem AtScales.mono {γ Z : X → ℝ} {Q Q'} (h : AtScales d γ Z Q) (l : ∀ N ≥ 1, ∀ S, Q N S → Q' N S) : AtScales d γ Z Q' :=
  h.imp fun _ h => ⟨h.1, fun K _ _ => (h.2 K).mono fun _ k N one H m => (k N one H m).imp fun _ x R _ _ _ => l N one _ (x R)⟩

end

end FormsAsCovers.Infinity.True
