import ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
import ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.FiniteExtension
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.GaloisLifts.LiftingRing.LiftSmoothness
open ArtinSoluble ArtinSoluble.CA Gal Function IsLocalRing Topology
variable (p : ℕ) [Fact p.Prime] {A B R R' T X Y : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing R'] [TopologicalSpace T]
  [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]

variable {p} {n : ℕ} {E : ImagQuad p} {F : Fld E} {b : Base F} {S : F.Lev}

def IsPDivisibleElement (g : F.G) : Prop := ∀ a : ℕ, ∃ h, h ^ p ^ a = g

theorem IsPDivisibleElement.x {g : F.G} (d : IsPDivisibleElement g) (f : 𝒴 n b S →+* R) : (pt f).x g = 1 := by
  have k (m : ℕ) : ((universalLift n b S).x g).map (Ideal.Quotient.mk (maximalIdeal _ ^ m)) = El.map (Ideal.Quotient.mk _) 1 := by
    obtain ⟨a, h⟩ := (Nil.nil_of_loc (isLocLift_universalLift n b S) (Ideal.Quotient.mk (maximalIdeal _ ^ m)) Ideal.mk_ker.ge).galPExt.pow_mem
    obtain ⟨g, rfl⟩ := d a
    obtain ⟨x, k, e⟩ := h g g.2
    obtain rfl : x = g ^ p ^ a := Subtype.ext e
    exact k.2.trans (El.map_one _).symm
  have sep {x y : 𝒴 n b S} (h : ∀ m : ℕ, Ideal.Quotient.mk (maximalIdeal _ ^ m) x = Ideal.Quotient.mk _ y) : x = y :=
    (IsHausdorff.eq_iff_smodEq (I := maximalIdeal (𝒴 n b S))).2 fun m => by rw [smul_eq_mul, Ideal.mul_top]; exact h m
  refine (congrArg (El.map f) (?_ : (universalLift n b S).x g = 1)).trans (El.map_one f)
  exact El.ext (Matrix.ext fun i l => sep fun m => congrArg (·.y i l) (k m)) (funext fun j => sep fun m => congrArg (·.e j) (k m))

end ArtinAllFields.GaloisLifts.LiftingRing.LiftSmoothness
