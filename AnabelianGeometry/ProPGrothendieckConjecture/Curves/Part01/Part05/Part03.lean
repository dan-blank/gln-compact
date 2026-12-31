import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Module
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.M (ciF)
variable {p : ℕ} [Fact p.Prime] {K κ Ω E Q : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group E] [Group Q]
section
variable {M : IntermediateField (Qb p) Ω} (ι : κ →+* Qb p) (h : Ge M →* Q) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ))
def actsAsExtensionElement (γ : RingAut Ω) (e : E) : Prop := ExtendsImageOnConstants ι π γ e ∧ ActsByRelation h γ fun y z => j z = e * j y * e⁻¹
variable {ι h j π}
theorem actsAsExtensionElement_mul {γ γ' e e'} (a : actsAsExtensionElement ι h j π γ e) (b : actsAsExtensionElement ι h j π γ' e') : actsAsExtensionElement ι h j π (γ * γ') (e * e') := by
  obtain ⟨⟨g, c, d⟩, a⟩ := a
  obtain ⟨⟨g', c', d'⟩, b⟩ := b
  refine ⟨⟨g * g', fun z => (congrArg γ (c' z)).trans (c _), fun z => by rw [map_mul, AlgEquiv.mul_apply, d, d']; rfl⟩, fun u => ?_⟩
  obtain ⟨v, v1, v2⟩ := b u
  obtain ⟨w, w1, w2⟩ := a v
  exact ⟨w, fun z => (w1 _).trans (congrArg γ (v1 z)), by simp only [w2, v2, mul_inv_rev, mul_assoc]⟩
variable (ji : Function.Injective j) (pk : π.ker = j.range) (zc : ∀ c : Q, (∀ s, s * c = c * s) → c = 1)
include pk
theorem actsAsExtensionElement_galois (u : Ge M) : actsAsExtensionElement ι h j π u.1.toRingEquiv (j (h u)) :=
  ⟨⟨1, fun c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap c), fun y => by rw [show π (j (h u)) = 1 from pk.ge ⟨_, rfl⟩]; rfl⟩,
    fun v => ⟨u * v * u⁻¹, fun z => congrArg (fun w => u.1 (v.1 w)) (u.1.symm_apply_apply z), by simp⟩⟩
include ji zc
theorem injective_projection_prod_conj : Function.Injective fun e => (π e, fun y => e * j y * e⁻¹) := fun e e' o => by
  obtain ⟨c, w⟩ := pk.le (π.eq_iff.1 (congrArg Prod.fst o))
  rw [zc c fun s => ji (by
    have : e * j s * e⁻¹ = e' * j s * e'⁻¹ := congrFun (congrArg Prod.snd o) s
    rw [map_mul, map_mul, w, mul_assoc, mul_inv_eq_iff_eq_mul.1 this]
    group), map_one] at w
  exact (inv_mul_eq_one.1 w.symm).symm
theorem actsAsExtensionElement_unique (hs : Function.Surjective h) {γ e e'} (a : actsAsExtensionElement ι h j π γ e) (b : actsAsExtensionElement ι h j π γ e') : e = e' := by
  obtain ⟨⟨g, c, d⟩, a⟩ := a
  obtain ⟨⟨g', c', d'⟩, b⟩ := b
  refine injective_projection_prod_conj ji pk zc (Prod.ext (AlgEquiv.ext fun y => ι.injective ((algebraMap _ Ω).injective (by rw [d, d', ← c, c']))) (funext (hs.forall.2 fun u => ?_)))
  obtain ⟨v, v1, v2⟩ := b u
  obtain ⟨w, w1, w2⟩ := a u
  obtain rfl : v = w := Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => (v1 z).trans (w1 z).symm))
  exact w2.symm.trans v2
end
variable [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem exists_action_openSubgroup_preserving_character {R : Type} [Monoid R] (J : Set Q) (O : OpenSubgroup Q) (ψ : O.toSubgroup →* R) : ∃ (Δ : Subgroup (MulAut Q)) (c : Δ →* MulAut O.toSubgroup),
    (∀ α, α ∈ Δ ↔ (Continuous α ∧ ∀ y, α y ∈ J ↔ y ∈ J) ∧ ∀ x : O.toSubgroup, ∃ y : O.toSubgroup, y.1 = α x ∧ ψ y = ψ x) ∧ (∀ α y, (c α y).1 = α.1 y) ∧ ∀ α x, ψ (c α x) = ψ x := by
  have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let Δ : Subgroup (MulAut Q) :=
    { carrier := {α | (Continuous α ∧ ∀ y, α y ∈ J ↔ y ∈ J) ∧ ∀ x : O.toSubgroup, ∃ y : O.toSubgroup, y.1 = α x ∧ ψ y = ψ x}
      one_mem' := ⟨⟨continuous_id, fun _ => .rfl⟩, fun x => ⟨x, rfl, rfl⟩⟩
      mul_mem' := fun {α β} u v => ⟨⟨u.1.1.comp v.1.1, fun y => (u.1.2 _).trans (v.1.2 y)⟩, fun x => by
        obtain ⟨y, e, f⟩ := v.2 x
        obtain ⟨z, e', f'⟩ := u.2 y
        exact ⟨z, by rw [e', e]; rfl, f'.trans f⟩⟩
      inv_mem' := fun {α} u => ⟨⟨Continuous.continuous_symm_of_equiv_compact_to_t2 (f := α.toEquiv) u.1.1, fun y => (u.1.2 _).symm.trans (by simp)⟩, fun x => by
        have m := AbsoluteGenusZero.mulAut_inv_mem_of_finiteIndex O.toSubgroup α (fun z m => by obtain ⟨y, e, -⟩ := u.2 ⟨z, m⟩; exact e ▸ y.2) x.2
        obtain ⟨y, e, f⟩ := u.2 ⟨_, m⟩
        obtain rfl : y = x := Subtype.ext (by simpa using e)
        exact ⟨⟨_, m⟩, rfl, f.symm⟩⟩ }
  obtain ⟨c, hc⟩ := l1_res (.id _) O.toSubgroup Δ fun α u z m => by obtain ⟨y, e, -⟩ := u.2 ⟨z, m⟩; exact (show y.1 = α z from e) ▸ y.2
  replace hc : ∀ α y, (c α y).1 = α.1 y := hc
  exact ⟨Δ, c, fun _ => .rfl, hc, fun α x => by obtain ⟨y, e, f⟩ := α.2.2 x; rwa [show c α x = y from Subtype.ext ((hc _ _).trans e.symm)]⟩
variable [IsAlgClosed Ω] {B : Finset Ω} {h : Ge (adjoin (Qb p) (B : Set Ω)) →* Q} {C₀ 𝓘} (gh : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 _ C₀ h)
  (ka : ∀ (γ : RingAut Ω) (g : RingAut (Qb p)), (∀ z ∈ B, γ z = z) → (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ∃ α : MulAut Q, Continuous α ∧ ActsByRelation h γ (α · = ·) ∧ ∀ y, α y ∈ ⋃₀ 𝓘 ↔ y ∈ ⋃₀ 𝓘)
include gh ka
variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [IsAlgClosure K κ] {ι : κ →+* Qb p} {j : Q →* E} {π : E →* (κ ≃ₐ[K] κ)}
  (jc : Continuous j) (ji : Function.Injective j) (pc : Continuous π) (pk : π.ker = j.range) (zc : ∀ c : Q, (∀ s, s * c = c * s) → c = 1)
include jc ji pc pk zc
omit jc ji pc pk zc ka gh
end ProPGrothendieck.CurveTowers.A
