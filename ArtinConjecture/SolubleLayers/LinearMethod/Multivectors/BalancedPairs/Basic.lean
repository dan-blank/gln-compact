import ArtinConjecture.SolubleLayers.LinearMethod.Weights
import ArtinConjecture.SolubleLayers.ZetaCocycles.Family
import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import ArtinConjecture.SolubleLayers.LinearMethod.LimitField
import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.Twists
import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
import ArtinConjecture.SolubleLayers.LinearMethod.Characters.BoundaryScales
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundarySize
import ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.L.Multivectors.BalancedPairs
open Filter Topology Loc Function
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {χ ψ : Chars Kˣ ℂ_[p]}
attribute [local instance] Vec.CoefficientExtension₂.ultra

def Pro (χ : Chars Kˣ ℂ_[p]) : Prop := ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(χ u : ℂ_[p]) - 1‖ < 1

def Kills {M : Type} [One M] (f : Kˣ → M) : Prop := ∀ (a : Kˣ) (k : ℕ), ¬ p ∣ k → a ^ k = 1 → f a = 1

theorem norm_root {a : Kˣ} {k : ℕ} (n : ¬ p ∣ k) (e : a ^ k = 1) : ‖(a : K)‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (n := k) (norm_nonneg _) (by rintro rfl; simp at n)).1 (by rw [← norm_pow, ← Units.val_pow_eq_pow_val, e]; simp)

theorem Pro.kills (h : Pro χ) : Kills χ := fun a k n e => by
  have l := h a (norm_root n e)
  have := Pow.pow_sub_linear l.le k
  rw [← Units.val_pow_eq_pow_val, ← map_pow, e, map_one, Units.val_one, sub_self, zero_sub, norm_neg, Pow.norm_nsmul p,
    Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 n)] at this
  exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (show ‖(χ a : ℂ_[p]) - 1‖ ≤ 0 by nlinarith)))

theorem Kills.ext {M : Type} [Monoid M] {f g : Kˣ →* M} (hf : Kills f) (hg : Kills g) (e : ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → f u = g u)
    (u : Kˣ) (h : ‖(u : K)‖ = 1) : f u = g u := by
  obtain ⟨m, c, v, k⟩ := Vec.CoefficientExtension₂.teich p h
  rw [hp.out.coprime_iff_not_dvd] at c
  rw [← div_mul_cancel u v, map_mul, map_mul, hf _ m c k, hg _ m c k, e v v.2]

theorem pro_comp (δ : Chars G ℂ_[p]) (π : Kˣ →ₜ* G) : Pro (δ.comp π) := fun _ _ => Chars.norm_sub_one_lt (p := p) δ _

theorem Pro.mul (h : Pro χ) (k : Pro ψ) : Pro (χ * ψ) := fun u n =>
  have l := max_lt (h u n) (k u n)
  (Pow.mul_sub_one_le l.le (le_max_left _ _) (le_max_right _ _)).trans_lt l

theorem Pro.lifts (h : Pro χ) {S : Vec.Site K E} {s : G →ₜ* Kˣ} (e : ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → s (S.π u) = u) : S.Lifts (χ.comp s) χ :=
  fun u n => congrArg Units.val (Kills.ext (f := ((χ.comp s).comp S.π).toMonoidHom) (g := χ.toMonoidHom) (pro_comp _ _).kills h.kills
    (fun v l => congrArg χ (e v l)) u n)

theorem algHom_add (k l : Emb p K → ℤ) : algHom (k + l) = algHom k * algHom l := by
  simp only [algHom, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem auxCharacterMap_mul_of_isAlg (h : IsAlg χ) (k : IsAlg ψ) : sm (χ * ψ) = sm χ * sm ψ := by
  rw [sm, (h.mul k).2, algHom_add, mul_div_mul_comm]; rfl

theorem sm_algHom_eq_one (k : Emb p K → ℤ) : sm (algHom k) = 1 := by rw [sm, (isAlg_algHom k).2, div_self']

theorem far_mul (a : IsAlg ψ) (pro : Pro ψ) {P : Vec.Pt K → Prop} (h : ∀ᶠ x in Vec.far 𝔈 K, P x) :
    ∀ᶠ x in Vec.far 𝔈 K, P ⟨x.n, x.η, ψ * x.χ⟩ := by
  have o := a.smooth.eventually_eq 1
  rw [Units.isEmbedding_val₀.nhds_eq_comap] at o
  obtain ⟨i, -, o⟩ := ((Metric.nhds_basis_closedBall_pow (Pow.inv_p_pos p) (Pow.inv_p_lt p)).comap _).eventually_iff.1 o
  have le {a b : ℕ} := pow_le_pow_of_le_one (m := a) (n := b) (Pow.inv_p_pos p).le (Pow.inv_p_lt p).le
  refine Vec.eventually_far.2 fun j => (Vec.eventually_far.1 h (i + j)).imp fun n h x l f =>
    h _ l ⟨f.even, (a.mul f.isAlg).1, fun u m => ?_, pro.mul f.pro⟩
  dsimp only
  rw [auxCharacterMap_mul_of_isAlg a f.isAlg, Chars.mul_apply, @o u (mem_closedBall_iff_norm.2 (m.trans (le (by omega)))), map_one, one_mul]
  exact f.sm_eq u (m.trans (le (by omega)))

theorem isLocal {S : Vec.Site K E} (h : S.IsUniv) : Blk.IsLocal E S.π :=
  ⟨1, fun u l => ⟨S.mem u (Pow.norm_of_sub_one l), (h.ℓ_π u (Pow.norm_of_sub_one l)).trans (one_smul _ _).symm⟩⟩

variable (𝔈 K)
theorem far_isFar : ∀ᶠ x in Vec.far 𝔈 K, ∃ j, Vec.IsFar 𝔈 j x := Vec.eventually_far.2 fun j => ⟨0, fun _ _ h => ⟨j, h⟩⟩

theorem far_near (c : ℕ) : ∀ᶠ x in Vec.far 𝔈 K, Blk.Near c x.χ := by
  obtain ⟨G, _, _, _, E, S, h⟩ := Vec.exists_isUniv K
  obtain ⟨s, e⟩ := h.exists_sec
  filter_upwards [h.eventually_far.1 (S.of_near ((isLocal h).near (C := ℂ_[p]) (R := ℂ_[p]) 1 c)), far_isFar 𝔈 K] with x a ⟨j, f⟩
  exact a _ (Pro.lifts f.pro e) _ fun u l => by simp [e u l]

end ArtinSoluble.L.Multivectors.BalancedPairs
