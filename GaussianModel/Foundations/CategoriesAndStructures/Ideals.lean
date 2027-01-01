import GaussianModel.Foundations.CategoriesAndStructures.TensorProduct
import GaussianModel.Foundations.Defs.TensorSubobjectAxioms

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] {A W : C} {ι κ P : Type} [Finite ι] [Finite κ]

def finsupps (P : Type) : Submodule ℝ (P → ℝ) :=
  ⟨⟨⟨{D | (support D).Finite}, fun h k => (h.union k).subset (support_add _ _)⟩, by simp⟩,
    fun c D h => Set.Finite.subset h (support_const_smul_subset c D)⟩

@[reducible] def divisors (P : Type) : Divisors where
  P := P
  group := finsupps P
  sup_mem h k := (Set.Finite.union h k).subset (support_sup _ _)
  degree := ⟨⟨fun D => ∑ᶠ p, D.1 p, fun D E => finsum_add_distrib D.2 E.2⟩, fun c D => (smul_finsum c D.1).symm⟩
  degree_nonneg _ h := finsum_nonneg h

abbrev DivisorGroup (P : Type) : Type := (divisors P).group

instance : Lattice (DivisorGroup P) := (fun 𝒟 : Divisors => (inferInstance : Lattice 𝒟.group)) (divisors P)

def dd : DivisorGroup P →ₗ[ℝ] ℝ := (divisors P).degree

def prime (p : P) : DivisorGroup P := ⟨Finsupp.single p (1 : ℝ), Finsupp.hasFiniteSupport _⟩

@[simp] theorem dd_prime_eq_one (p : P) : dd (prime p) = 1 := (finsum_eq_single _ p fun q h => by simp [prime, h]).trans (by simp [prime])

theorem im_image (f : A ⟶ W) : (im fun _ : Unit => (imageSubobject f).arrow) = im fun _ => f :=
  (im_eq_im (factorThruImageSubobject f) (by simp)).symm

def auxiliaryTransform : Subobject W ≃o SumSubobject W Unit := RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun Y => im fun _ => Y.arrow) fun X Y =>
  ⟨fun l => (exists_lift (ev_unit_inj _) l).elim fun u h => Subobject.le_of_comm u (congrFun h ()),
    fun l => im_le_im (X.ofLE Y l) (by simp)⟩) fun X => by obtain ⟨A, f, rfl⟩ := exists_im_unit X; exact ⟨_, im_image f⟩

theorem shf_eq_im_arrow (Y : Subobject W) : auxiliaryTransform Y = im fun _ => Y.arrow := rfl

@[simp] theorem size_ofSubobject (χ : C → ℝ) [Adds χ] (Y : Subobject W) : size χ (auxiliaryTransform Y) = χ Y := size_im χ (ev_unit_inj _)

theorem isQuot_ofSubobject_cokernel (Y : Subobject W) : IsQuot (auxiliaryTransform Y) ⊤ (cokernel Y.arrow) :=
  ⟨le_top, W, _, cokernel.π _, ev_unit_inj (𝟙 W), im_epi _, inferInstance, fun a =>
    (elements_exact_of_exact (ShortComplex.exact_cokernel Y.arrow) a).trans (by simp [shf_eq_im_arrow, mem_im, funext_iff])⟩

variable [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] (τ : Twists C P) {D E : DivisorGroup P}

theorem ofSubobject_twist (I : Subobject (𝟙_ C)) (Y : Subobject W) : auxiliaryTransform (twist I Y) = act (auxiliaryTransform I) (auxiliaryTransform Y) := by
  simp only [shf_eq_im_arrow, act, im_times, push_im]; exact im_image _

def power (p : P) (Δ : ℝ) : UnitSubobject C := if 0 < Δ then auxiliaryTransform (τ.O p Δ) else 1

@[simp] theorem power_zero (p : P) : power τ p 0 = 1 := by simp [power]
@[simp] theorem rank_one_ideal : rnk (1 : UnitSubobject C) = 1 := (size_top _).trans (by simp [Spectator.unit.rank])
@[simp] theorem ideal_degree_one : dgr (1 : UnitSubobject C) = 0 := (size_top _).trans (by simp [Spectator.unit.degree])

def ideal (D : DivisorGroup P) : UnitSubobject C := ∏ᶠ p, power τ p (D.1 p)

@[simp] theorem ideal_zero : ideal τ 0 = ⊤ := finprod_eq_one_of_forall_eq_one (power_zero τ)

variable (W) in
def amb (D : ι → DivisorGroup P) (N : DivisorGroup P) : SumSubobject W ι := lat W fun i => ideal τ (N - D i)

variable {D E : ι → DivisorGroup P} {N M : DivisorGroup P}

@[simp] theorem ambient_self_eq_top : amb W τ (fun _ : ι => N) N = ⊤ := by ext; simp [amb, lat]

end GaussianFoundations.Bridge
