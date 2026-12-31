import ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.LatticeMembership
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

omit [Fact (7 ≤ p)] [HasQuad K] [NeZero N] in
theorem algebraMap_gOf (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ (a b : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ)
    (D : Emb p K → ℤ) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K), algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D →
    (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (gOf 𝔉 j Ω k)) = fun k : Vec.Two N F →₀ ℕ =>
      ext0 (fun x => monom m D (a * x⁻¹ * b) * algebraMap (NormalClosureIntegers K) ℂ_[p] (nrmInv x)) (Vec.latPt (𝔉.b j) k) := by
  filter_upwards [ArtinAllFieldsProofs.AnalyticPairing.Frame.eventually_latPt_inv_mem (F := F) 𝔉] with j hj a b m D Ω hΩ
  funext k
  by_cases hu : ∃ x : GL (Fin N) K, (x : Vec.Mat K N) = Vec.latPt (𝔉.b j) k
  · obtain ⟨x, hx⟩ := hu
    have hval : Function.Injective (Units.val : GL (Fin N) K → Vec.Mat K N) := Units.val_injective
    have h := congrFun hΩ (x⁻¹, 1)
    simp only [Function.comp_apply, stdFn, Set.indicator_of_mem (hj k x hx), mul_one] at h
    simp only [gOf, ext0]
    rw [← hx, hval.extend_apply, hval.extend_apply, map_mul, h]
  · simp only [gOf, ext0]
    rw [Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
    simp

end ArtinAllFieldsProofs.AnalyticPairing
