import GaussianModel.Foundations.CategoriesAndStructures.StructureOfCategory
import GaussianModel.Foundations.CategoriesAndStructures.Defs
import GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {P ι κ : Type} [Finite ι] [Finite κ] {W W' : C} {L : Lin} (τ : Twists C P) {X Y B : SumSubobject W ι} {V : DivisorGroup P}

def gap (T X Y : SumSubobject W ι) : ℝ := dgr ((X ⊔ T) ⊔ (Y ⊔ T)) - dgr ((X ⊔ T) ⊓ (Y ⊔ T))

theorem gap_eq (T X Y : SumSubobject W ι) : gap T X Y = 2 * dgr (X ⊔ Y ⊔ T) - dgr (X ⊔ T) - dgr (Y ⊔ T) := by
  rw [gap, sup_sup_distrib_right X Y]; linarith [size_modular degree (X ⊔ T) (Y ⊔ T)]

theorem distance_eq_gap (p : P) (Δ : ℝ) (X Y : Subobject W) : τ.distance p Δ X Y = gap (act (auxiliaryTransform (τ.O p Δ)) ⊤) (auxiliaryTransform X) (auxiliaryTransform Y) / Δ := by
  simp only [Twists.distance, gap, ← size_ofSubobject degree, (auxiliaryTransform (W := W)).map_sup, (auxiliaryTransform (W := W)).map_inf, ofSubobject_twist, (auxiliaryTransform (W := W)).map_top]

structure Realizes [World L] (δ : PrimeDivisors L P) (c : Chart L W) : Prop where
  bdl {ι : Type} [Finite ι] (X : SumSubobject W ι) : Bdl (c X)
  ht_eq {ι : Type} [Finite ι] {X : SumSubobject W ι} : Sat X ⊤ → ht (c X) = -dgr X
  distAt_eq {ι : Type} [Finite ι] {X Y : SumSubobject W ι} (p : P) {Δ : ℝ} : Sat X ⊤ → Sat Y ⊤ → 0 < Δ →
    distAt (Δ • δ.div p) (c X) (c Y) = gap (act (auxiliaryTransform (τ.O p Δ)) ⊤) X Y / Δ

def Chart.comp {L' : Lin} [Ranked L] [Ranked L'] (c : Chart L W) (e : Emb L L') : Chart L' W :=
  ⟨e.toHom.comp c.toHom, c.spec, fun X => (e.rk_eq _).trans (c.rk_eq X)⟩

variable {Z : Flow} {π : Primes Z} {τ : Twists C π.P} {A : Z → Subobject W}

theorem Realizes.exists_code [World L] {δ : PrimeDivisors L π.P} {φ : Chart L W} (r : Realizes τ δ φ) (h : IsCode π τ A) : ∃ c : Code L π,
    Realizes τ c.toPrimeDivisors φ ∧ (∀ z, c.A z = φ (auxiliaryTransform (A z))) ∧ (IsLipschitz π τ A → c.Lipschitz) ∧ (IsFaithful A → c.Faithful) := by
  have s z := (isQuot_ofSubobject_cokernel _).bundle_iff.1 (h.subbundle z)
  have inj {z z'} (e : φ (auxiliaryTransform (A z)) = φ (auxiliaryTransform (A z'))) : A z = A z' :=
    auxiliaryTransform.injective ((φ.le_of_sat (s z') le_top e.le).antisymm (φ.le_of_sat (s z) le_top e.ge))
  have d {a : ℝ} (pos : 0 < a) p z z' := 
    (r.distAt_eq p (s z') (s z) (mul_pos (mul_pos pos (Z.exp_pos z)) (π.pos_pos p))).trans (distance_eq_gap ..).symm
  refine ⟨⟨δ, fun z => φ (auxiliaryTransform (A z)), fun _ => r.bdl _, Metric.uniformContinuous_iff.2 ?_, ?_, fun ε p => ?_, ?_⟩, r, fun _ => rfl,
    .imp fun _ k a p => by simpa only [d p] using k a p, fun k u p e => k u p fun z => inj (e z)⟩
  · simp only [dist_eq_rk, ← φ.map_sup, ← φ.map_inf, φ.rk_eq, ← (auxiliaryTransform (W := W)).map_sup, ← (auxiliaryTransform (W := W)).map_inf, size_ofSubobject]; exact h.continuous
  · simp only [r.ht_eq (s _), size_ofSubobject]; exact h.height_le
  · exact (h.congruent ε p).imp fun a k => by simpa only [d k.1] using k
  · exact h.exists_ne.imp fun _ => .imp fun _ => mt inj

end GaussianFoundations.Bridge
