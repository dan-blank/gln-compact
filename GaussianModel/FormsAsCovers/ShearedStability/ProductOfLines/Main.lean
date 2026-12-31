import GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.Twist
import GaussianModel.FormsAsCovers.ShearedStability.StableValues.Induced
import GaussianModel.FormsAsCovers.ShearedStability.StableValues.Sums
import GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.Bogomolov
import GaussianModel.AllRanks.Complexes.StabilityConditions

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Finset RamanujanBound RamanujanBound.Axes FormsAsCovers.Shear.Lines
open scoped UpperHalfPlane

section
variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]

structure IsProduct (k : Constants) (T : Cond M) (S : Cond V) (row : ℤ → M → V) : Prop where
  mem (X) : T.P X ↔ ∀ n, S.P (row n X)
  Z {X} : T.P X → T.Z X = ∑ n ∈ k.rows, k.coeff n * S.Z (row n X)
  mass_le {X} : T.P X → T.mass X ≤ k.upper * ∑ n ∈ k.rows, S.mass (row n X)
  le_mass {X} (n) : T.P X → S.mass (row n X) ≤ k.lower n * T.mass X

theorem IsProduct.of_iso {k : Constants} {T : Cond M} {S : Cond V} {ρ ρ' : ℤ → M → V} (h : IsProduct k T S ρ) (e : ∀ n X, ρ n X ≅ ρ' n X) :
    IsProduct k T S ρ' := by
  constructor <;> simp only [← S.Z_iso (e _ _), ← S.mass_iso (e _ _), ← S.P.prop_iff_of_iso (e _ _)]
  exacts [h.mem, h.Z, h.mass_le, h.le_mass]

namespace Lines
variable {r : ℕ} [NeZero r] {R : Type} [Ring R] [BigLength R] {S : Stable (Val R)} {z : ℍ}

variable (r) in
def point (v : ℕ) : ℍ := ⟨⟨0, 80 * r * ((exists_built_up_push r).choose + v) + 1⟩, by positivity⟩

theorem generated_up {v : ℕ} {θ : ℝ} {B} (h : (stable r S (point r v)).below θ B) {n : ℤ} (l : |n| ≤ v) :
    Generated ((stable r S (point r v)).below (θ + 1 / 20)) ((up r R).obj (((space r).twist R n).obj (((lines r).toSpace.push R).obj B))) := by
  refine ((generated_of_built ((exists_built_up_push r).choose_spec R B)).map ((lines r).twist R fun _ => n) ?_).iso ((upTwist r R n).app _).symm
  rintro _ ⟨s, a, m, rfl⟩
  refine .of ((below_twist (below_twist (below_perm h s) m) fun _ => l).mono ?_)
  rw [add_assoc, add_le_add_iff_left, ← add_mul, ← mul_div_assoc, div_le_iff₀ (point r v).im_pos]
  linarith [show (point r v).im = 80 * r * ((exists_built_up_push r).choose + v) + 1 from rfl]

theorem exists_induced [IsTriangulated M] [HasCoproducts.{0} M] [HasProductsOfShape ℕ M] (S : Stable (Val R)) (v : ℕ)
    {G : M ⥤ (space r).Large R} {F} [G.CommShift ℤ] [G.IsTriangulated] [∀ ι : Type, PreservesColimitsOfShape (Discrete ι) G] (j : F ⊣ G)
    (zero : ∀ X, IsZero (G.obj X) → IsZero X) (h : ∀ θ B, (stable r S (point r v)).below θ B →
      Generated (fun X => ∃ (n : ℤ) (B' : _), |n| ≤ v ∧ (stable r S (point r v)).below (θ + 1 / 20) B' ∧
        X = ((space r).twist R n).obj (((lines r).toSpace.push R).obj B')) (G.obj (F.obj (((lines r).toSpace.push R).obj B)))) :
    ∃ T : Stable M, Induced T.toCond (stable r S (point r v)).toCond fun X => (up r R).obj (G.obj X) := by
  refine (stable r S (point r v)).induce ((upAdj r R).comp j) (fun X z => zero X <| Large.isZero_iff.2 fun n k =>
    le_zero_iff.1 ((cohomologyLength_le_up _ n k).trans (Large.isZero_iff.1 z _ k).le)) fun θ B b => (h θ B b).map (up r R) ?_
  rintro _ ⟨n, B', l, b, rfl⟩
  convert generated_up b l using 2; ring

end Lines
end

end FormsAsCovers.Shear
