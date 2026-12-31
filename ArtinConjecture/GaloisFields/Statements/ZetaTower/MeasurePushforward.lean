import ArtinConjecture.GaloisFields.Statements.ZetaTower.OneLevel
import ArtinConjecture.GaloisFields.Statements.ZetaTower.ExactLocalFactors
import ArtinConjecture.SolubleLayers.ZetaCocycles.Statement
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra Polynomial
open scoped Classical
noncomputable section
namespace ArtinGalois.ZZ
open ArtinGalois.Z
section
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {A : Type} [CommRing A] (X : Family B L A)
def IsPushforwardZetaMeasure {G : Type} [CommGroup G] [TopologicalSpace G] (star : Bool) (S T : Set (Place p)) (η : L.toSubgroup →ₜ* ℤ_[p]ˣ)
    (γ : L.toSubgroup →ₜ* G) (Θ : Iwasawa A G) : Prop :=
  ∀ x ∈ X.pts, ∀ (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup), ∃ S' T' f', IsSetSeq S S' ∧ IsSetSeq T T' ∧
    IsFnSeq (fun g => if (γ g : G ⧸ U.toSubgroup) = c then ofZp p (η g) else 0) f' ∧
    (∀ᶠ m in NatHyperfilter, IsFn (X.π x m).G (S' m) (f' m)) ∧
    HasLim (fun m => B.katzThetaMeasure star (X.π x m) (S' m) (T' m) (f' m)) (x ((Iwasawa.proj U Θ).coeff c))
end
def Tame : Prop := LocalCorrespondence.LLC → LocWell → TwEx → ForallPadicBases fun p _ B => ∀ (K : IntermediateField ℚ Qb) [NumberField K] (v : QPlace) (τ φ : GQ),
  K.fixingSubgroup ≤ B.E → v.char ≠ p → τ ∈ v.I ⊓ K.fixingSubgroup → IsFrob K.fixingSubgroup v φ →
  (∀ (χ : GQ → ℂ_[p]) n, IsChar (v.D ⊓ K.fixingSubgroup) Set.univ χ → (∀ g ∈ v.I ⊓ K.fixingSubgroup, χ g ^ p ^ n = 1) →
    χ τ = 1 → ∀ g ∈ v.I ⊓ K.fixingSubgroup, χ g = 1) →
  ∃ (g : ℂ_[p][X]) (d : GQ) (c : ℂ_[p]), (∀ i, g.coeff i ∈ WittSubring p) ∧ g.eval 1 = -1 ∧ d ∈ v.D ⊓ K.fixingSubgroup ∧ c ∈ WittSubring p ∧
    ‖c‖ = 1 ∧ ∀ (π : Form) (γ : Fin π.N → GQ → ℂ_[p]) (n : ℕ), π.G = K.fixingSubgroup → π.IsSumAt B.ι v γ →
      (∀ i, ∀ x ∈ v.I ⊓ π.G, γ i x ^ p ^ n = 1) →
      π.H B.ι v = ∏ i with γ i τ = 1, (1 - C (γ i φ) * X) ∧ ∃ (e : ℂ) (Hd : ℂ[X]) (m : ℤ),
        B.ι e = ∏ i, γ i d * c * g.eval (γ i τ) ∧
        Hd.map B.ι = ∏ i with γ i τ = 1, (C ((Ideal.absNorm (π.pl v).asIdeal : ℂ_[p])⁻¹) - C (γ i φ) * X) ∧
        ∃ r : ℝ, ∀ s : ℂ, r < s.re → let y := ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-s)
          π.gamma (π.pl v) s * Hd.eval y = e * y ^ m * (π.euler (π.pl v)).eval y
end ArtinGalois.ZZ
