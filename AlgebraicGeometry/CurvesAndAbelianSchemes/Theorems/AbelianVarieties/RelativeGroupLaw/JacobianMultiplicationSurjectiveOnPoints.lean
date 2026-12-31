import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianUnramifiedOfUnit
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianEtaleOfUnit
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianMultipleAsComposition
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.RelativeDimensionPreconnected
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nsmul_surjective_of_isAlgClosed_of_connectedSpace

set_option autoImplicit false

noncomputable section

p2m_open "KaehlerDifferential Algebra TensorProduct Algebra.TensorProduct"

universe u

namespace R1NeronObjE8

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

def basePt (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) : SchemeHomOver t f :=
  ⟨t ≫ g.1, by rw [Category.assoc, g.2, Category.comp_id]⟩

def transl (G : RelativeGroupLaw R f) (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    A ⟶ A :=
  (G.mul f (basePt g f) RelativeGroupLaw.idPoint).1

theorem comp_transl (G : RelativeGroupLaw R f) (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (y : SchemeHomOver t f) :
    y.1 ≫ transl G g = (G.mul t (basePt g t) y).1 := by
  have h := G.mul_natural f t y.1 y.2 (basePt g f) RelativeGroupLaw.idPoint
  have h1 : GoodReductionJacobian.schemeHomOverComp y.1 y.2 (basePt g f) = basePt g t := by
    apply Subtype.ext
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, basePt]
    rw [← Category.assoc, y.2]
  have h2 : GoodReductionJacobian.schemeHomOverComp y.1 y.2 (RelativeGroupLaw.idPoint (f := f)) = y :=
    Subtype.ext (Category.comp_id y.1)
  rw [h1, h2] at h
  exact (congrArg Subtype.val h)

theorem basePt_id (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    basePt g (𝟙 (Spec (CommRingCat.of R))) = g :=
  Subtype.ext (Category.id_comp g.1)

theorem basePt_one (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    basePt (G.one (𝟙 (Spec (CommRingCat.of R)))) t = G.one t := by
  have h := G.one_natural (𝟙 (Spec (CommRingCat.of R))) t t (Category.comp_id t)
  rw [← h]
  rfl

theorem basePt_mul (G : RelativeGroupLaw R f)
    (g g' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    basePt (G.mul _ g g') t = G.mul t (basePt g t) (basePt g' t) :=
  G.mul_natural (𝟙 (Spec (CommRingCat.of R))) t t (Category.comp_id t) g g'

theorem transl_one (G : RelativeGroupLaw R f) :
    transl G (G.one (𝟙 (Spec (CommRingCat.of R)))) = 𝟙 A := by
  unfold transl
  rw [basePt_one, G.one_mul]

theorem transl_comp_transl (G : RelativeGroupLaw R f)
    (g g' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    transl G g ≫ transl G g' = transl G (G.mul _ g' g) := by
  have h := comp_transl G g' f (G.mul f (basePt g f) RelativeGroupLaw.idPoint)
  change (G.mul f (basePt g f) RelativeGroupLaw.idPoint).1 ≫ transl G g' = _
  rw [h, transl, basePt_mul, G.mul_assoc]

theorem transl_leftInverse (G : RelativeGroupLaw R f)
    (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    Function.LeftInverse (transl G (G.inv _ g)) (transl G g) := by
  intro a
  change (transl G g ≫ transl G (G.inv _ g)) a = a
  rw [transl_comp_transl, G.inv_mul_cancel, transl_one]
  rfl

theorem transl_rightInverse (G : RelativeGroupLaw R f)
    (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    Function.RightInverse (transl G (G.inv _ g)) (transl G g) := by
  intro a
  change (transl G (G.inv _ g) ≫ transl G g) a = a
  rw [transl_comp_transl, G.mul_inv_cancel, transl_one]
  rfl

theorem isOpenMap_transl (G : RelativeGroupLaw R f)
    (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    IsOpenMap (transl G g) := by
  intro U hU
  rw [Set.image_eq_preimage_of_inverse (transl_leftInverse G g) (transl_rightInverse G g)]
  exact hU.preimage (transl G (G.inv _ g)).continuous

theorem nsmul_eq_pow (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (x : SchemeHomOver t f) :
    letI := G.pointGroup t
    G.nsmul t n x = x ^ n := by
  let := G.pointGroup t
  induction n with
  | zero => rfl
  | succ n ih => rw [G.nsmul_succ, pow_succ, ih]; rfl

open GoodReductionJacobian.RelativeGroupLaw (coe_nsmul_eq_comp_schemeNsmul)
theorem _root_.GoodReductionJacobian.RelativeGroupLaw.nsmul_surjective_of_isAlgClosed_of_connectedSpace {K : Type u} [Field K] [IsAlgClosed K] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of K)} [Smooth f] [ConnectedSpace A]
    (G : RelativeGroupLaw K f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : IsUnit (n : K)) :
    Function.Surjective (G.nsmul (𝟙 (Spec (CommRingCat.of K))) n) := by
  classical
  have : JacobsonSpace A := LocallyOfFiniteType.jacobsonSpace f

  obtain ⟨d, hd⟩ := AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace f
  have := hd
  have : Etale (G.schemeNsmul n) := FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension.R1NeronObjE4.groupLaw_etale_schemeNsmul G hcomm d n hn
  have hopenφ : IsOpenMap (G.schemeNsmul n) := (G.schemeNsmul n).isOpenMap

  let grp : CommGroup (SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) :=
    { G.pointGroup _ with mul_comm := fun a b => hcomm _ a b }
  have hpow : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f, G.nsmul _ n y = y ^ n :=
    fun y => nsmul_eq_pow G _ n y

  let cp : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f → A :=
    fun y => y.1 (IsLocalRing.closedPoint K)
  have hcp_closed : ∀ y, IsClosed ({cp y} : Set A) := fun y => (pointEquivClosedPoint f y).2
  have hcp_inj : Function.Injective cp := fun y y' h =>
    (pointEquivClosedPoint f).injective (Subtype.ext h)
  have hcp_surj : ∀ a : A, IsClosed ({a} : Set A) → ∃ y, cp y = a := fun a ha =>
    ⟨(pointEquivClosedPoint f).symm ⟨a, ha⟩, by simp [cp]⟩

  let ψ : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f → (A ⟶ A) :=
    fun g => G.schemeNsmul n ≫ transl G g
  have hψopen : ∀ g, IsOpen (Set.range (ψ g)) := by
    intro g
    have : (ψ g : A → A) = transl G g ∘ G.schemeNsmul n := by
      funext a; rfl
    rw [this]
    exact ((isOpenMap_transl G g).comp hopenφ).isOpen_range
  have hcpψ : ∀ g y, cp (g * G.nsmul _ n y) = ψ g (cp y) := by
    intro g y
    have h1 : (G.mul _ g (G.nsmul _ n y)).1 = y.1 ≫ ψ g := by
      have h2 := comp_transl G g (𝟙 (Spec (CommRingCat.of K))) (G.nsmul _ n y)
      rw [basePt_id] at h2
      rw [← h2, coe_nsmul_eq_comp_schemeNsmul, Category.assoc]
    show (G.mul _ g (G.nsmul _ n y)).1 (IsLocalRing.closedPoint K) =
      ψ g (y.1 (IsLocalRing.closedPoint K))
    rw [h1]
    rfl

  let S : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) := Set.range (G.nsmul _ n)
  have hV : ∀ g (a : A), IsClosed ({a} : Set A) → a ∈ Set.range (ψ g) →
      ∃ y, cp (g * G.nsmul _ n y) = a := by
    rintro g a ha ⟨z₀, hz₀⟩
    obtain ⟨z, hzF, hzc⟩ := nonempty_inter_closedPoints (Z := (ψ g) ⁻¹' {a}) ⟨z₀, hz₀⟩
      ((ha.preimage (ψ g).continuous).isLocallyClosed)
    obtain ⟨y, hy⟩ := hcp_surj z hzc
    exact ⟨y, by rw [hcpψ, hy]; exact hzF⟩
  have hV' : ∀ g y, cp (g * G.nsmul _ n y) ∈ Set.range (ψ g) := fun g y => ⟨cp y, (hcpψ g y).symm⟩

  let O₁ : Set A := ⋃ g ∈ S, Set.range (ψ g)
  let O₂ : Set A := ⋃ g ∈ Sᶜ, Set.range (ψ g)
  have hO₁ : IsOpen O₁ := isOpen_biUnion fun g _ => hψopen g
  have hO₂ : IsOpen O₂ := isOpen_biUnion fun g _ => hψopen g
  have hcover : Set.univ ⊆ O₁ ∪ O₂ := by
    intro a _
    by_contra ha
    have hC : IsClosed (O₁ ∪ O₂)ᶜ := (hO₁.union hO₂).isClosed_compl
    obtain ⟨b, hbC, hbc⟩ :=
      nonempty_inter_closedPoints (Z := (O₁ ∪ O₂)ᶜ) ⟨a, ha⟩ hC.isLocallyClosed
    obtain ⟨y, rfl⟩ := hcp_surj b hbc
    have hy1 : cp y ∈ Set.range (ψ y) := by
      have := hV' y 1
      rwa [show G.nsmul _ n (1 : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) = 1 from
        G.nsmul_unit _ n, mul_one] at this
    apply hbC
    by_cases hyS : y ∈ S
    · exact Or.inl (Set.mem_biUnion hyS hy1)
    · exact Or.inr (Set.mem_biUnion hyS hy1)
  have hdisj : Set.univ ∩ (O₁ ∩ O₂) = ∅ := by
    rw [Set.univ_inter, Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hp1, hp2⟩
    obtain ⟨g, hgS, hpg⟩ := Set.mem_iUnion₂.mp hp1
    obtain ⟨g', hg'S, hpg'⟩ := Set.mem_iUnion₂.mp hp2
    have hopen : IsOpen (Set.range (ψ g) ∩ Set.range (ψ g')) := (hψopen g).inter (hψopen g')
    obtain ⟨c, ⟨hc1, hc2⟩, hcc⟩ :=
      nonempty_inter_closedPoints (Z := Set.range (ψ g) ∩ Set.range (ψ g')) ⟨p, hpg, hpg'⟩
        hopen.isLocallyClosed
    obtain ⟨y, hy⟩ := hV g c hcc hc1
    obtain ⟨y', hy'⟩ := hV g' c hcc hc2
    have heq : g * G.nsmul _ n y = g' * G.nsmul _ n y' := hcp_inj (hy.trans hy'.symm)
    obtain ⟨w, hw⟩ := hgS
    apply hg'S
    refine ⟨w * y * y'⁻¹, ?_⟩
    rw [hpow] at hw ⊢
    rw [hpow, hpow] at heq
    rw [mul_pow, mul_pow, inv_pow, hw, heq, mul_inv_cancel_right]
  rcases (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_univ) O₁ O₂ hO₁ hO₂ hcover hdisj
    with h1 | h2
  · intro x
    obtain ⟨g, hgS, hxg⟩ := Set.mem_iUnion₂.mp (h1 (Set.mem_univ (cp x)))
    obtain ⟨y, hy⟩ := hV g (cp x) (hcp_closed x) hxg
    have hx : g * G.nsmul _ n y = x := hcp_inj hy
    obtain ⟨w, hw⟩ := hgS
    refine ⟨w * y, ?_⟩
    rw [hpow] at hw ⊢
    rw [hpow] at hx
    rw [mul_pow, hw, hx]
  · exfalso
    obtain ⟨g, hgS, hxg⟩ := Set.mem_iUnion₂.mp (h2 (Set.mem_univ (cp 1)))
    obtain ⟨y, hy⟩ := hV g (cp 1) (hcp_closed 1) hxg
    have h1' : g * G.nsmul _ n y = 1 := hcp_inj hy
    apply hgS
    refine ⟨y⁻¹, ?_⟩
    rw [hpow] at h1' ⊢
    rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_left h1').symm

end R1NeronObjE8

end
end S_GoodReductionJacobian_RelativeGroupLaw_nsmul_surjective_of_isAlgClosed_of_connectedSpace
end FermatProofs
end
