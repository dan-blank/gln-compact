import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.NearlyExactCohomology
import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Defs
import GaussianModel.FormsAsCovers.GenericFibre.Descent.RoofLayers
import GaussianModel.FormsAsCovers.HallTheorem.Gluing.RankLift
import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.SubobjectBounds
import GaussianModel.FormsAsCovers.ShearedStability.Slopes
import GaussianModel.FormsAsCovers.GenericFibre.Band.Nodes

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing RamanujanBound.Descent FormsAsCovers.Sheaf Rational ZeroObject
open FormsAsCovers.Shear (InHeart)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {r' : ℕ} {𝔸 : Axes 𝒜 r}
  {𝔹 : Axes 𝒜 r'} {R : Type} [Ring R] [BigLength R] {g : G} {a : ℤ} {X Y Z : 𝔸.Mod R}

theorem koszulHomologyLength_le {M : GrMod 𝒜 (Spaces R)} (K : GradedComplex 𝒜 R) {j : ℤ} (e : M.map (isFinite R).ι ≅ (K.homology j).map (toQuot R))
    (ex : ∀ j a, defect 𝔹 (K.X j) (deg 𝔹 g a) (deg 𝔹 g (a + 1)) (deg 𝔹 g (a + 1 + 1)) = 0) {f : ℤ × ℤ → ℝ} (pos : ∀ p, 0 ≤ f p)
    (h : ∀ i n, elen ((K.homology i).obj (deg 𝔹 g n)) = .ofReal (f (i, n))) :
    koszulHomologyLength 𝔹 g M a ≤ loss r' * ∑ p ∈ (Icc (j - (r' + 3)) (j + (r' + 3))).erase j ×ˢ Icc (a - (r' + 5)) (a + (r' + 5)), f p := by
  have k := serreQuotientLength_congr ((koszulMap (𝔸 := 𝔹) (g := g) (a := a) (isFinite R).ι M).symm ≪≫
    ShortComplex.homologyMapIso (koszulIso e.hom fun n _ => (GrMod.isIso_iff e.hom).1 e.isIso_hom _) ≪≫ koszulMap (toQuot R) (K.homology j))
  rw [serreQuotientLength_obj, elength_koszul_homology_eq_defect] at k
  choose I first second using exists_boundaries K
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (sum_nonneg fun _ _ => pos _)) (k.trans_le ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact defect_le (o := j) (j := j) (Z := (K.cycles ·)) (H := (K.homology ·)) first second (fun j a _ => ex j a) (fun i m z n l => (h i n).trans_le <|
    ENNReal.ofReal_le_ofReal (single_le_sum (f := f) (fun _ _ => pos _) (mk_mem_product (mem_erase.2 ⟨z, mem_Icc.2 m⟩) (mem_Icc.2 l)))) (.inr (.inr rfl))

variable (finer : ∀ i, ∃ n : ℕ, 𝔸.x i ^ n ∈ Ideal.span (.range 𝔹.x))
include finer

theorem defect_cech (K : GradedComplex 𝒜 R) (j) : defect 𝔹 (((𝔸.cech R).obj K).X j) (deg 𝔹 g a) (deg 𝔹 g (a + 1)) (deg 𝔹 g (a + 1 + 1)) = 0 := by
  obtain ⟨ι, _, N, p, s, e, inv⟩ := 𝔸.exists_charts K j
  generalize ((𝔸.cech R).obj K).X j = M at *
  refine (Grand.ParametrisedFamilies.gauge R).eq_zero fun v z => ?_
  have : v = ∑ k, onKoszulIndex r' (s k) _ (onKoszulIndex r' (p k) _ v) := funext fun T => by
    have := congr(((GrMod.eval 𝒜 _ (deg 𝔹 g (a + 1))).map $e).hom (v T))
    rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply] at this
    rw [Finset.sum_apply]; exact this.symm
  rw [this]
  refine Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨i, inv⟩ := inv k
  obtain ⟨u, e⟩ := (kos_exact (𝔸 := 𝔹) (fun _ => good_of_inverts (𝔸.form i) (finer i) inv _) le_rfl (sub_add_cancel ..) (deg_succ 𝔹 g a) (deg_succ ..)
    (onKoszulIndex r' (p k) _ v)).1 (by rw [kos_onKoszulIndex, z, map_zero])
  exact ⟨_, (kos_onKoszulIndex (s k) u).trans (congrArg _ e)⟩

theorem koszulHomologyLength_spaces (V : Ordinary 𝒜) (j X) : koszulHomologyLength 𝔹 g ((V.spaces 𝔸 R j).obj X) a ≤
    loss r' * ∑ p ∈ (Icc (j - (r' + 3)) (j + (r' + 3))).erase j ×ˢ Icc (a - (r' + 5)) (a + (r' + 5)),
      ((V.apply ((FinPart.map (𝔸.twist R (deg 𝔹 g p.2))).obj X)).obj.hl 0 p.1).toReal := by
  have e (j) : ((V.operation 𝔸 R).rows j).obj X.obj ≅ (sections 𝔸 R j).obj ((V.operation 𝔸 R).F.obj X.obj.cx) :=
    ((V.operation 𝔸 R).rows j).mapIso X.obj.complexIso ≪≫ (Localization.fac (W := Rational.weak 𝔸 R) ((V.operation 𝔸 R).F ⋙ sections 𝔸 R j)
      (fun _ _ f h => isIso_sections j _ ((V.operation 𝔸 R).weak f h)) (𝔸.Q R)).app X.obj.cx
  generalize (V.operation 𝔸 R).F.obj X.obj.cx = K at e
  refine koszulHomologyLength_le (M := (V.spaces 𝔸 R j).obj X) (j := j) ((𝔸.cech R).obj K) (e j) (fun j _ => defect_cech finer K j) (fun _ => ENNReal.toReal_nonneg) fun i n => ?_
  rw [ENNReal.ofReal_toReal (Large.cohomologyLength_ne_top₂ (V.apply _).2 _ _), ← V.serreQuotientLength_rows]
  exact (serreQuotientLength_congr ((GrMod.eval 𝒜 _ (deg 𝔹 g n)).mapIso (e i))).symm

end FormsAsCovers.GenericFibreTheory.Test
