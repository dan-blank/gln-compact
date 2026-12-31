import GaussianModel.FormsAsCovers.GenericFibre.Band.RegularModuleImage
import GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits Filter Topology RamanujanBound Rational Functor
open NullSerreQuotient (Q)
open GrMod (mapCoefficientsFunctor)
open scoped NNReal

variable {G B σ : Type} [AddCommGroup G] [Ring B] [SetLike σ B] {𝒜 : G → σ} {J : Type} [Fintype J] (d : J → G) {C C' K S : Type*} [Category C] [Abelian C]
  [Category C'] [Abelian C'] [Category K] [Abelian K] [SemiLength K] {w : ℕ → ℝ≥0} {μ : ℝ}

theorem isIso_desc_image {X : C} {p q : X ⟶ X} (sum : p + q = 𝟙 X) (idem : p ≫ p = p) : IsIso (biprod.desc (image.ι p) (image.ι q)) := by
  obtain rfl := eq_sub_of_add_eq' sum
  refine ⟨biprod.lift (factorThruImage _) (factorThruImage _), ?_, by simp⟩
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> rw [← cancel_epi (factorThruImage _), ← cancel_mono (image.ι _)] <;> simp [idem]

theorem row_map [Length C] (a : J) {X Y : GrMod 𝒜 C} (f : X ⟶ Y) : (Modules.row 𝒜 d C a).map ((toModules 𝒜 d C).map f) = f.app (d a) := NullSerreQuotient.lift_map ..

theorem map_map [Length C] [Length C'] (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1] {X Y : GrMod 𝒜 C}
    (f : X ⟶ Y) : (Modules.map 𝒜 d T).map ((toModules 𝒜 d C).map f) = (toModules 𝒜 d C').map ((mapCoefficientsFunctor 𝒜 T).map f) := NullSerreQuotient.lift_map ..

theorem row_comm [Length C] [Length C'] (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1] (a : J)
    {X Y : Modules 𝒜 d C} (f : X ⟶ Y) : (Modules.row 𝒜 d C' a).map ((Modules.map 𝒜 d T).map f) = T.map ((Modules.row 𝒜 d C a).map f) := by
  let i : Q _ ⋙ Modules.map 𝒜 d T ⋙ Modules.row 𝒜 d _ a ⟶ Q _ ⋙ Modules.row 𝒜 d _ a ⋙ T := ⟨fun _ => 𝟙 _, fun _ _ g => (Category.comp_id _).trans <|
    ((Modules.row 𝒜 d C' a).congr_map (map_map d T g)).trans <| (row_map ..).trans <| (T.congr_map (row_map d a g)).symm.trans (Category.id_comp _).symm⟩
  exact ((_ ≫= NullSerreQuotient.natTrans_app i Y.out).trans (Category.comp_id _)).symm.trans <| ((NullSerreQuotient.natTrans i).naturality f).trans <|
    (NullSerreQuotient.natTrans_app i X.out =≫ _).trans (Category.id_comp _)

theorem share_of_le [SemiLength C'] (ρ : C ⥤ C') [ρ.Additive] [PreservesFiniteLimits ρ] [PreservesFiniteColimits ρ] {X N : C} {p p' : X ⟶ X}
    (sum : p + p' = 𝟙 X) (q : X ⟶ N) (_ : Epi q) (h : RamanujanBound.rank (ρ.map (p ≫ q)) ≤ μ * len (ρ.obj N))
    (h' : RamanujanBound.rank (ρ.map (p' ≫ q)) ≤ (1 - μ) * len (ρ.obj N)) : len (ρ.obj (image (image.ι p ≫ q))) = μ * len (ρ.obj N) := by
  have k := rank_add_le (ρ.map (p ≫ q)) (ρ.map (p' ≫ q))
  rw [← Functor.map_add, ← Preadditive.add_comp, sum, Category.id_comp, rank_of_epi] at k
  rw [← rank_map_eq_len, ← rank_epi_comp (ρ.map (factorThruImage p)), ← map_comp, image.fac_assoc]; linarith

theorem exists_split [SemiLength C'] {D M ι : Type*} [Category D] [Category M] [Abelian M] (K : D ⥤ M) (Φ : M ⥤ C) [Φ.PreservesEpimorphisms] {F : D}
    (ρ : ι → C ⥤ C') [∀ a, (ρ a).Additive] [∀ a, PreservesFiniteLimits (ρ a)] [∀ a, PreservesFiniteColimits (ρ a)] {p p' : Φ.obj (K.obj F) ⟶ _}
    (sum : p + p' = 𝟙 _) (idem : p ≫ p = p) (h : ∀ ⦃N⦄ (q : K.obj F ⟶ N), (∀ f : F ⟶ F, ∃ c, q ≫ c = K.map f ≫ q) → ∀ a,
      RamanujanBound.rank ((ρ a).map (p ≫ Φ.map q)) ≤ μ * len ((ρ a).obj (Φ.obj N)) ∧ RamanujanBound.rank ((ρ a).map (p' ≫ Φ.map q)) ≤ (1 - μ) * len ((ρ a).obj (Φ.obj N))) :
    ∃ i : image p ⊞ image p' ≅ Φ.obj (K.obj F), ∀ a, HasShare K Φ F (len <| (ρ a).obj ·) (biprod.inl ≫ i.hom) μ ∧
      HasShare K Φ F (len <| (ρ a).obj ·) (biprod.inr ≫ i.hom) (1 - μ) := by
  refine ⟨@asIso _ _ _ _ _ (isIso_desc_image sum idem), fun a => ?_⟩
  rw [asIso_hom, biprod.inl_desc, biprod.inr_desc]
  exact ⟨fun _ q _ k => share_of_le _ sum _ inferInstance (h q k a).1 (h q k a).2,
    fun _ q _ k => share_of_le _ ((add_comm ..).trans sum) _ inferInstance (h q k a).2 (by rw [sub_sub_cancel]; exact (h q k a).1)⟩

variable [SemiLength C] [SemiLength C'] (E : K ⥤ C) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] [Scales E 1]

abbrev value (X : GrMod 𝒜 (Family K w)) : Modules 𝒜 d (Limit C (hyperfilter ℕ) w) := (toModules 𝒜 d _).obj (X.map (terms E _ w ⋙ Q _))

variable {E} (act : S → (E ⟶ E))

structure Over (X : GrMod 𝒜 (Family K w)) {Y : Modules 𝒜 d (Limit C (hyperfilter ℕ) w)} (b : S → (Y ⟶ Y)) where
  e : value d E X ≅ Y
  comm (g : S) : (toModules 𝒜 d _).map (X.mapNat (whiskerRight (seqNat fun _ => act g) (Q _))) ≫ e.hom = e.hom ≫ b g

variable {d act} {X : GrMod 𝒜 (Family K w)} {Y : Modules 𝒜 d (Limit C (hyperfilter ℕ) w)} {b : S → (Y ⟶ Y)}

namespace Over
variable (h : Over d act X b) {T : C ⥤ C'} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1]

variable (d X) in
def onValue (p : E ⋙ T ⟶ E ⋙ T) : (Modules.map 𝒜 d (Limit.map T _ w)).obj (value d E X) ⟶ (Modules.map 𝒜 d (Limit.map T _ w)).obj (value d E X) :=
  (toModules 𝒜 d (Limit C' _ w)).map (X.mapNat (whiskerRight (farNat T p) (Q _)))

def proj (p : E ⋙ T ⟶ E ⋙ T) : (Modules.map 𝒜 d (Limit.map T _ w)).obj Y ⟶ (Modules.map 𝒜 d (Limit.map T _ w)).obj Y :=
  (Modules.map 𝒜 d (Limit.map T _ w)).map h.e.inv ≫ onValue d X p ≫ (Modules.map 𝒜 d (Limit.map T _ w)).map h.e.hom

variable {p p' : E ⋙ T ⟶ E ⋙ T}

variable [Nonempty S] (closed : Closed act) (gen : Generic act) (hμ : μ ∈ Set.Icc 0 1) (hp : ∀ A, RamanujanBound.rank (p.app A) ≤ μ * len A)
  {N : Modules 𝒜 d (Limit C (hyperfilter ℕ) w)} (q : Y ⟶ N) (keeps : ∀ g, ∃ c, q ≫ c = b g ≫ q) (a : J)
include closed gen hμ hp keeps

theorem rank_le : RamanujanBound.rank ((Modules.row 𝒜 d _ a).map (h.proj p ≫ (Modules.map 𝒜 d (Limit.map T _ w)).map q)) ≤
    μ * len ((Modules.row 𝒜 d _ a).obj ((Modules.map 𝒜 d (Limit.map T _ w)).obj N)) := by
  have k := Closed.rank_limit closed hp hμ gen (A := X.obj (d a)) ((Modules.row 𝒜 d _ a).map (h.e.hom ≫ q)) fun g => (keeps g).elim fun c e =>
    ⟨(Modules.row 𝒜 d _ a).map c, by rw [← map_comp, Category.assoc, e, ← reassoc_of% h.comm]; exact (map_comp ..).trans (row_map d a _ =≫ _)⟩
  have l : len ((Modules.row 𝒜 d _ a).obj ((Modules.map 𝒜 d (Limit.map T _ w)).obj N)) = 1 * len ((Modules.row 𝒜 d _ a).obj N) :=
    len_obj (Limit.map T _ w) ((Modules.row 𝒜 d _ a).obj N)
  rw [l, one_mul, proj, Category.assoc, Category.assoc, ← map_comp, map_comp (Modules.row 𝒜 d _ a), map_comp (Modules.row 𝒜 d _ a),
    row_comm d _ a (h.e.hom ≫ q)]
  exact (rank_comp_le_right ..).trans ((congrArg RamanujanBound.rank (row_map d a _ =≫ _)).trans_le (k.trans (mul_le_mul_of_nonneg_left (rank_le_tgt _) hμ.1)))

end Over

end FormsAsCovers.GenericFibreTheory.Bands
