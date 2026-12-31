import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.CrossingNumbers
import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Main
import GaussianModel.FormsAsCovers.GenericFibre.Band.RegularModuleImage
import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HeartExistence

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Descent Rational Bands
open FormsAsCovers.Shear (InHeart tw)
open FormsAsCovers.Hall.Angles.Regular (Divisible eq_of_eval_intCast_eq)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {r' : ℕ} {𝔸 : Axes 𝒜 r}
  {𝔹 : Axes 𝒜 r'} {R : Type} [Ring R] [BigLength R] {d : Divisible 𝔸} {F X : 𝔸.Mod R} {c : ℝ}

variable (d) in
def IsPoint (X : 𝔸.Mod R) (c : ℝ) : Prop := ∀ q, X.obj.chi (d.deg q) = c

theorem additive_chi (a : G) : TriAdditive fun X : 𝔸.Mod R => X.obj.chi a := by apply chi_additive

theorem chi_tw (p q : ℚ) : ((tw 𝔸 R (d.deg p)).obj X).obj.chi (d.deg q) = X.obj.chi (d.deg (q + p)) := by simp [Large.chi]

open Polynomial in
theorem exists_point {q} (h : F.obj.chi (d.deg q) ≠ 0) : ∃ (X : 𝔸.Mod R) (c : ℝ), c ≠ 0 ∧ IsPoint d X c := by
  obtain ⟨p, -, e⟩ := d.exists_poly F
  replace h : p ≠ 0 := by rintro rfl; simp [e] at h
  induction p using degree_lt_wf.induction generalizing F with | _ p ih
  by_cases z : taylor 1 p - p = 0
  · have per : Function.Periodic p.eval 1 := fun x => by simpa [taylor_eval] using congrArg (eval x) (sub_eq_zero.1 z)
    have k : p = C (p.eval 0) := eq_of_eval_intCast_eq fun n => by simpa using per.int_mul_eq n
    exact ⟨F, p.eval 0, fun z => h (by rw [k, z, map_zero]), fun q => (e q).trans ((congrArg _ k).trans eval_C)⟩
  refine ih _ ((degree_sub_lt_left (degree_taylor p 1) (by simpa) (by simp)).trans_eq (degree_taylor p 1)) (F := cone (0 : F ⟶ (tw 𝔸 R (d.deg 1)).obj F)) (fun q => ?_) z
  have := additive_chi (d.deg q) (ext_cone (0 : F ⟶ (tw 𝔸 R (d.deg 1)).obj F))
  simp only [chi_tw, e, Rat.cast_add, Rat.cast_one] at this
  rw [eval_sub, taylor_eval]; linarith

theorem IsPoint.onMod (h : IsPoint d X c) {A : Mat_ (Deg 𝒜)} (mem : ∀ i, (A.X i).g ∈ d.deg '' Set.Ici 0) :
    IsPoint d (((onMod 𝔸 R).obj A).obj X) (c * Fintype.card A.ι) := fun q => by
  have add := additive_chi (𝔸 := 𝔸) (R := R) (d.deg q)
  have sum (n) (f : Fin n → 𝔸.Mod R) (h : ∀ i, (f i).obj.chi (d.deg q) = c) : (⨁ f).obj.chi (d.deg q) = c * n := by
    induction n with
    | zero => simpa using add.zero ((IsZero.iff_id_eq_zero (⨁ f)).2 (biproduct.hom_ext _ _ nofun))
    | succ n ih => exact ((add.iso (finIso f)).trans (add.biprod ..)).trans (by rw [ih _ fun _ => h _, h]; push_cast; ring)
  refine (add.iso (matSum (Rational.onMod 𝔸 R ⋙ (evaluation _ _).obj X) A ≪≫ (biproduct.reindex (Fintype.equivFin A.ι).symm _).symm)).trans (sum _ _ fun i => ?_)
  obtain ⟨p, -, e⟩ := mem ((Fintype.equivFin A.ι).symm i)
  exact (add.iso ((onModIso 𝔸 R _).app X)).trans (by rw [← e]; exact (chi_tw p q).trans (h _))

theorem IsPoint.apply {V : Ordinary 𝒜} {n : ℤ → ℕ} (h : IsPoint d X (c * altSum (n ·))) (fin : n.support.Finite) (mem : V.IsIn (d.deg '' Set.Ici 0)) :
    IsPoint d (V.apply X) (c * altSum (count V n ·)) := by
  induction V generalizing X n with
  | nil => exact h
  | cons x V ih =>
    obtain ⟨⟨a, b⟩, mem⟩ := List.forall_mem_cons.1 mem
    refine ih (X := cone (((Rational.onMod 𝔸 R).map x.hom).app X)) (n := count [x] n) (fun q => ?_) (finite_count _ fin) mem
    have e := additive_chi (d.deg q) (ext_cone (((Rational.onMod 𝔸 R).map x.hom).app X))
    have k (c : ℝ) : (fun j => c * n j).support.Finite := fin.subset fun j => by simp
    simp only [h.onMod a q, h.onMod b q] at e
    simp only [count, Nat.cast_add, mul_comm (n _), Nat.cast_mul]
    rw [altSum_add (a := fun j => _ * n (j + 1)) ((k _).preimage (add_left_injective 1).injOn) (k _), altSum_const_mul, altSum_const_mul,
      altSum_shift (n ·), zpow_one]
    linarith

variable [Module ℝ G] [Algebra ℚ R] {A : Tests.Ample 𝔸} (H : Heart R d A)

end FormsAsCovers.GenericFibreTheory.Test
