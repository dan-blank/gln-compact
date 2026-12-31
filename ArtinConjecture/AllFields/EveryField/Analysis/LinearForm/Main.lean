import ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Zeros
import ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.Holomorphy
import ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.Boundedness
import ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.Overconvergence
import ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.Value
import ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.OverconvergentProductPreliminaries
import ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.HeckeFunctionApproximation
import ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.WeakSum
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}

variable {θ : E.𝔸 Λ} {z ϖ : Kˣ} {ω a : Λ} {n q : ℕ} {χ : Chars G C} {m : Emb p K → ℤ}

theorem isOver_of_mul (hn : n ≠ 0) (h : (n * θ).IsOver) : θ.IsOver := by
  obtain ⟨y, hy, e⟩ := Bdry.IsOver.exists_sum h (fun _ : Unit => (n : Iwasawa Λ G)) (by
    refine Ideal.mul_mem_right _ _ ?_
    rw [← map_natCast (algebraMap (Iwasawa Λ G) (E.𝔸 Λ))]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨(), rfl⟩))
  simp only [Finset.univ_unique, Finset.sum_singleton, map_natCast] at e
  have reg : IsSMulRegular Λ (n : Λ) := fun a b hab => nsmul_right_injective hn (by simpa [nsmul_eq_mul] using hab)
  have : y default = θ := (IsSMulRegular.of_flat (S := E.𝔸 Λ) reg) (by
    simp only [map_natCast, smul_eq_mul]; rw [e, mul_comm])
  exact this ▸ hy default

variable (hρ : P.IsSub ρ)
include hρ

theorem HasBdry.weakSum_of_hasBoundary (h : HasBdry F P ρ S Z θ) : HasAdicSumModPowers (fun α => mu F P.s S Λ (fun x => algebraMap _ _ (poleMeasure Z α (P.hk ρ 1 x))) α) θ :=
  ThetaMeasures.MeasureCoefficientBound.WeakSum.weakSum_mu_poleMeasure_of_hasBdry hρ (ThetaMeasures.MeasureCoefficientBound.exists_compactSupport_approx_heckeFunction hρ) h

variable (hι : IsPointWithWeightVariable K ι)
include hι

theorem HasBdry.cont (h : HasBdry F P ρ S Z θ) (hz : (z : K) = p) (hω : Eig F P ρ S Z (P.ctr ρ z) 1 ω) (sc : IsScal C F S P.s b ι l c (P.hiIn Λ))
    (hb : P.big ≤ b) : Cont 𝔈 S P.s b ι l c (ω • Iwasawa.of Λ (S.π z ^ N)) θ (thetaU (C := C) S ι P ρ Z) :=
  ⟨ThetaMeasures.MeasureCoefficientBound.cont_hol hρ hι h hz hω sc hb, ThetaMeasures.MeasureCoefficientBound.cont_bdd hρ hι h hz hω sc hb,
    ThetaMeasures.MeasureCoefficientBound.cont_isOver hρ hι h hz hω sc hb (HasBdry.weakSum_of_hasBoundary hρ h) (fun _ _ hn hx => isOver_of_mul hn hx), ThetaMeasures.MeasureCoefficientBound.cont_value hρ hι h hz hω (HasBdry.weakSum_of_hasBoundary hρ h) (fun _ _ hn hx => isOver_of_mul hn hx) sc hb⟩

end ArtinAllFields.EF.An
