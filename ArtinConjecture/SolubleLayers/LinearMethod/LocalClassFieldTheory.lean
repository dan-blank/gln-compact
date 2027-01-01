import ArtinConjecture.SolubleLayers.LinearMethod.ClassFieldTheory.ArtinMapComparison
import ArtinConjecture.SolubleLayers.LinearMethod.ArtinMap
noncomputable section
namespace ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {K M : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] M]
  {G : Type} [CommGroup G] [TopologicalSpace G] [T2Space G]

theorem onUnits_injective : Function.Injective (onUnits (K := K) (G := G)) := fun φ ψ h =>
  DFunLike.coe_injective ((map_continuous φ).ext_on (ClassFieldTheory₃.dense K) (map_continuous ψ) fun s ⟨u, e⟩ => by
    rw [← ClassFieldTheory₃.onUnits_eq φ e, ← ClassFieldTheory₃.onUnits_eq ψ e, h])

theorem hasDeg_artinMap {u : Kˣ} {n : ℕ} (h : ‖(u : K)‖ ^ Module.finrank ℚ_[p] K = ‖(p : ℚ_[p])‖ ^ n) : HasDeg (art K u).1 n := 
  (ClassFieldTheory₃.hasDeg_iff (mk_art_eq_artin K u).symm n).2 h

theorem exists_artin_eq {s : K.fixingSubgroup} {n : ℕ} (h : HasDeg s.1 n) :
    ∃ u : Kˣ, ‖(u : K)‖ ^ Module.finrank ℚ_[p] K = ‖(p : ℚ_[p])‖ ^ n ∧ artin K u = QuotientGroup.mk s := 
  (ClassFieldTheory₃.exists_artin_eq h).imp fun _ e => ⟨(ClassFieldTheory₃.hasDeg_iff e n).1 h, e⟩

theorem onUnits_eq (φ : K.fixingSubgroup →ₜ* G) {u : Kˣ} {s : K.fixingSubgroup} (h : artin K u = QuotientGroup.mk s) :
    onUnits φ u = φ s := ClassFieldTheory₃.onUnits_eq φ h

theorem onUnits_surjective [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    Function.Surjective (onUnits (K := K) (G := G)) := fun f =>
  (ClassFieldTheory₃.exists_hom f).imp fun _ h => DFunLike.ext _ _ fun u => h u _ (mk_art_eq_artin K u).symm

theorem cyclotomicCharacter_artinMap (u : Kˣ) : ((cyclotomicCharacter (PadicAlgCl p) p (art K u).1.toRingEquiv : ℤ_[p]) : ℚ_[p]) =
    Algebra.norm ℚ_[p] (u : K) * (p : ℚ_[p]) ^ (-(Algebra.norm ℚ_[p] (u : K)).valuation) := ClassFieldTheory₃.cyclotomic (mk_art_eq_artin K u).symm

end ArtinSoluble.L
