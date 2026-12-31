import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.LevelOneAction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModelOverRationals
import GaussianModel.Foundations.Ideles.Main

open Filter Topology Function NumberField IsDedekindDomain
open GaussianFoundations.Ideles (Class Place primeClass pnorm)
open SteinbergRankThree (classNorm primeUnder)
open GaussianFoundations LanglandsGroupTheory
open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove)
open scoped Classical

noncomputable section
open Subgroup (normalizer)
open GaussianFoundations.Motives (GalQ Qbar)
namespace GeneralLinearForms.Unique.FeedP

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V : Subgroup G}
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_nrm (g : G) : g ∈ normalizer (V : Set G) ↔ Normalises g V := forall_congr' fun _ => Iff.comm
def cj (g : normalizer (V : Set G)) : V →ₜ* V where
  toMonoidHom := .mk' (fun v => ⟨g.1⁻¹ * v * g, (MovesP.mem ((mem_nrm _).1 g.2) _).2 v.2⟩) fun _ _ => Subtype.ext (by simp [mul_assoc])
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
theorem normalizerConj_val (g : normalizer (V : Set G)) (v : V) : (cj g v).1 = g.1⁻¹ * v * g := rfl

variable (V) (E : Type) [Field E] [NumberField E]
def CharactersAreHeckeCharacters : Prop := ∃ (d : normalizer (V : Set G) →* Gal(E/ℚ)) (art : HCh E ≃* (V →ₜ* Circle)), Surjective d ∧ ∀ g, (d g = 1 ↔ g.1 ∈ V) ∧
  (∀ χ, art (mv (d g) χ) = (art χ).comp (cj g)) ∧
  ∀ χ, (∀ v x : V, x.1 = (g * v) ^ orderOf (d g) → art χ x = 1) → ∀ᶠ w in cofinite, back (d g) w = w → χ (primeClass w) = 1
end

theorem count {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K] (k : IntermediateField F K) [FiniteDimensional F k] :
    k.fixingSubgroup.relIndex (normalizer (k.fixingSubgroup : Set Gal(K/F))) = Nat.card Gal(k/F) := by
  have m (σ : normalizer (k.fixingSubgroup : Set Gal(K/F))) (x : k) : σ.1 x ∈ k := by
    refine (InfiniteGalois.fixedField_fixingSubgroup k).le ((IntermediateField.mem_fixedField_iff _ _).2 fun τ t => ?_)
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 ((MovesP.mem ((mem_nrm _).1 σ.2) _).2 t) x x.2
    simpa using congrArg σ.1 this
  have (σ : normalizer (k.fixingSubgroup : Set Gal(K/F))) : ∃ r : Gal(k/F), ∀ x, (r x : K) = σ.1 x :=
    let f : k →ₐ[F] k := (σ.1.toAlgHom.comp k.val).codRestrict k.toSubalgebra (m σ)
    ⟨.ofBijective f f.bijective, fun _ => rfl⟩
  choose r hr using this
  let R : _ →* Gal(k/F) := .mk' r fun σ τ => AlgEquiv.ext fun x => Subtype.ext (by simp [hr])
  have s : Surjective R := fun δ => by
    have e (x : k) : δ.liftNormal K x = δ x := δ.liftNormal_commutes K x
    refine ⟨⟨δ.liftNormal K, fun τ => ?_⟩, AlgEquiv.ext fun x => Subtype.ext ((hr _ x).trans (e x))⟩
    simp only [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h x a => ?_, fun h x a => ?_⟩
    · obtain ⟨y, b⟩ := δ.surjective ⟨x, a⟩
      obtain rfl : δ.liftNormal K y = x := (e y).trans (congrArg Subtype.val b)
      simp [h y y.2]
    · have := h _ (δ ⟨x, a⟩).2
      rw [← e] at this
      simpa using this
  have : k.fixingSubgroup.subgroupOf _ = R.ker := Subgroup.ext fun σ => by
    rw [Subgroup.mem_subgroupOf, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h => AlgEquiv.ext fun x => Subtype.ext ((hr σ x).trans (h x x.2)), fun h x a => (hr σ ⟨x, a⟩).symm.trans (by rw [show r σ = 1 from h]; rfl)⟩
  rw [Subgroup.relIndex, this, Subgroup.index_ker, MonoidHom.range_eq_top.2 s, Subgroup.card_top]

variable {E : Type} [Field E] [NumberField E]

theorem mv_prime (δ : Gal(E/ℚ)) (χ : HCh E) : ∀ᶠ w in cofinite, mv δ χ (primeClass w) = χ (primeClass (back δ w)) := by
  obtain ⟨N, n, h⟩ := Ideles.Facts.exists_U_le_ker χ
  filter_upwards [SteinbergRankThree.eventually_classNorm_primeClass δ.toRingEquiv.toRingHom n] with w k
  obtain ⟨u, a, b⟩ := k 1 (by rw [pow_one]; exact (MovesP.pnorm_back δ w).symm)
  show χ (classNorm δ.toRingEquiv.toRingHom (primeClass w)) = _
  rw [b, pow_one, map_mul, h u a, mul_one]; rfl

theorem complex {x : E} (h : x ^ 2 = -1) : IsTotallyComplex E := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun r => by
  have := congrArg (InfinitePlace.embedding_of_isReal r) h
  rw [map_pow, map_neg, map_one] at this
  nlinarith [sq_nonneg (InfinitePlace.embedding_of_isReal r x)]⟩

end GeneralLinearForms.Unique.FeedP
