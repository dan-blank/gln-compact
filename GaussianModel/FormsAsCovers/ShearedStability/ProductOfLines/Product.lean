import GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.Segre
import GaussianModel.FormsAsCovers.ShearedStability.GradedRows.Embedding
import GaussianModel.FormsAsCovers.ShearedStability.StableValues.Defs

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

namespace FormsAsCovers.Shear.Segre
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large TensorProduct Paths

variable {G A α : Type} [AddCommGroup G] [DecidableEq G] [Ring A] [SetLike α A] [AddSubgroupClass α A] (𝒜 : G → α) [GradedRing 𝒜]
  {H B β : Type} [AddCommGroup H] [DecidableEq H] [Ring B] [SetLike β B] [AddSubgroupClass β B] (ℬ : H → β) [GradedRing ℬ] {r s : ℕ}
  (R : Type) [Ring R]

abbrev toValues := curry 𝒜 ℬ (ModuleCat.{0} R) ⋙ GrMod.mapCoefficientsFunctor ℬ (whole 𝒜 R)

abbrev ofValues := GrMod.mapCoefficientsFunctor ℬ (split 𝒜 R) ⋙ uncurry 𝒜 ℬ _

instance : PreservesFiniteLimits (toValues 𝒜 ℬ R) := comp_preservesFiniteLimits ..

instance : PreservesFiniteColimits (toValues 𝒜 ℬ R) := comp_preservesFiniteColimits ..

instance : PreservesFiniteLimits (split 𝒜 R) := (split 𝒜 R).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteLimits (ofValues 𝒜 ℬ R) := comp_preservesFiniteLimits ..

instance : PreservesFiniteColimits (ofValues 𝒜 ℬ R) := comp_preservesFiniteColimits ..

instance (b) : PreservesFiniteLimits (slice 𝒜 ℬ (ModuleCat.{0} R) b) := comp_preservesFiniteLimits (curry 𝒜 ℬ _) (GrMod.eval ℬ _ b)

instance (b) : PreservesFiniteColimits (slice 𝒜 ℬ (ModuleCat.{0} R) b) := comp_preservesFiniteColimits (curry 𝒜 ℬ _) (GrMod.eval ℬ _ b)

def mapAdj {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] {S : C ⥤ D} {T : D ⥤ C} [S.Additive] [T.Additive] (j : S ⊣ T) :
    GrMod.mapCoefficientsFunctor ℬ S ⊣ GrMod.mapCoefficientsFunctor ℬ T :=
  ⟨GrMod.mapFNat ℬ j.unit, GrMod.mapFNat ℬ j.counit, fun _ => GrMod.hom_ext fun _ => j.left_triangle_components _,
    fun N => GrMod.hom_ext fun b => j.right_triangle_components (N.obj b)⟩

variable {𝒜 ℬ R} (𝔸 : Axes 𝒜 r) (𝔹 : Axes ℬ s)

theorem saturated_cech_map {R' : Type} [Ring R'] (T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod ℬ (ModuleCat.{0} R')) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] (j : Fin (r + 1) → Fin (s + 1)) (h : ∀ i (M : GrMod 𝒜 (ModuleCat.{0} R)), Inverts 𝔸.h (𝔸.x i) M → Inverts 𝔹.h (𝔹.x (j i)) (T.obj M)) (K b) :
    𝔹.Saturated ((T.mapHomologicalComplex _).obj ((𝔸.cech R).obj K)) b :=
  have i K := (𝔹.loc R').prop_iff_of_iso (T.mapDerivedCategoryFactors.app K)
  𝔹.saturated_of_loc ((i _).1 (𝔸.cech_induction ((𝔹.loc R').inverseImage T.mapDerivedCategory)
    (fun k _ c => (i _).2 (𝔹.loc_of_inverts (𝔹.form (j k)) (fun _ t => t _) fun n => h k _ (c n))) K)) b

variable [BigLength R]

theorem mlen_quotient_eq_zero_of_le {W : Type} [AddCommGroup W] [Module R W] {P Q : Submodule R W} (h : moduleLength R (W ⧸ P) = 0) (l : P ≤ Q) : moduleLength R (W ⧸ Q) = 0 :=
  le_zero_iff.1 ((moduleLength_le_of_surjective _ (Submodule.factor_surjective l)).trans h.le)

section
variable (x : Form 𝒜) (y : Form ℬ)

omit [BigLength R] in
theorem act_pow (M : GrMod (deg 𝒜 ℬ) (ModuleCat.{0} R)) (n : ℕ) (a b) :
    M.act (a, b) (n • (form x y).g + (a, b)) ((form x y).x ^ n) = M.act (a, b) (n • x.g + a, n • y.g + b) ((x.x ^ n) ⊗ₜ (y.x ^ n)) :=
  congrArg _ (Algebra.TensorProduct.tmul_pow ..)

theorem faint_ofValues {N} (h : Pairing.faint ℬ (Paths 𝒜 R) y.x N) : Pairing.faint _ R (form x y).x ((ofValues 𝒜 ℬ R).obj N) := by
  refine (form x y).faint_iff.2 fun ⟨a, b⟩ => ?_
  have z := ENNReal.tsum_eq_zero.1 (y.faint_iff.1 h b) a
  refine mlen_quotient_eq_zero_of_le ((moduleLength_congr (LinearMap.quotKerEquivOfSurjective _ (pmap_surjective (Submodule.mkQ_surjective _)))).trans z)
    fun (v : piece 𝒜 R a (N.obj b)) m => ?_
  let p : N.obj b →+ piece 𝒜 R a (N.obj b) := .mk' (fun w => ⟨_, path_mem (a := a) (x := 1) w⟩) fun _ _ => Subtype.ext (smul_add ..)
  rw [← show p v = v from Subtype.ext v.2]
  refine Submodule.iSup_induction _ (motive := fun w => p w ∈ _) ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val m))
    (fun n w e => Submodule.mem_iSup_of_mem n ?_) (p.map_zero ▸ Submodule.zero_mem _) fun _ _ a b => p.map_add .. ▸ Submodule.add_mem _ a b
  rw [act_pow]
  refine Subtype.ext (show (N.act b _ (y.x ^ n)).hom (_ • _ • w) = 0 from ?_)
  rw [map_smul, map_smul, e, smul_zero, smul_zero]

end

instance : Derives 𝔹 (axes 𝔸 𝔹) (ofValues 𝒜 ℬ R) := derives_of_exact _ _ _ fun _ h _ => faint_ofValues (𝔸.form _) (𝔹.form _) (h _)

variable (R)

@[irreducible] def pushRight (b : H) : Right (axes 𝔸 𝔹) 𝔸 (slice 𝒜 ℬ (ModuleCat.{0} R) b) := (nonempty_right _ _ _ fun _ h _ => h _).some

def push (b : H) : (axes 𝔸 𝔹).Large R ⥤ 𝔸.Large R := (pushRight R 𝔸 𝔹 b).F

instance (b) : (push R 𝔸 𝔹 b).CommShift ℤ := (pushRight R 𝔸 𝔹 b).shift

instance (b) : (push R 𝔸 𝔹 b).IsTriangulated := (pushRight R 𝔸 𝔹 b).tri

@[irreducible] def spreadRight : Right (axes 𝔸 𝔹) 𝔹 (toValues 𝒜 ℬ R) := (nonempty_right _ _ _ fun M h b =>
  ENNReal.tsum_eq_zero.2 fun a => (moduleLength_congr (pieceEquiv ((slice 𝒜 ℬ _ b).obj M) a)).trans (h _)).some

def spread : (axes 𝔸 𝔹).Large R ⥤ 𝔹.Large (Paths 𝒜 R) := (spreadRight R 𝔸 𝔹).F

instance : (spread R 𝔸 𝔹).CommShift ℤ := (spreadRight R 𝔸 𝔹).shift

instance : (spread R 𝔸 𝔹).IsTriangulated := (spreadRight R 𝔸 𝔹).tri

theorem exists_spreadAdj : ∃ j : derive 𝔹 (axes 𝔸 𝔹) (ofValues 𝒜 ℬ R) ⊣ spread R 𝔸 𝔹, IsIso j.counit := by
  obtain ⟨j, h, -⟩ := (spreadRight R 𝔸 𝔹).exists_adj (S := ofValues 𝒜 ℬ R) ((mapAdj ℬ (splitAdj 𝒜 R)).comp (equiv 𝒜 ℬ _).toAdjunction)
  refine ⟨j, h fun M => ?_⟩
  rw [Adjunction.comp_counit_app]
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ ((GrMod.isIso_iff _).2 fun _ => ((splitWhole 𝒜 R).app _).isIso_hom))
    ((equiv 𝒜 ℬ _).counitIso.app M).isIso_hom

instance : (spread R 𝔸 𝔹).Full := have ⟨j, _⟩ := exists_spreadAdj R 𝔸 𝔹; j.fullyFaithfulROfIsIsoCounit.full

instance : (spread R 𝔸 𝔹).Faithful := have ⟨j, _⟩ := exists_spreadAdj R 𝔸 𝔹; j.fullyFaithfulROfIsIsoCounit.faithful

variable {R 𝔸 𝔹}

end FormsAsCovers.Shear.Segre
