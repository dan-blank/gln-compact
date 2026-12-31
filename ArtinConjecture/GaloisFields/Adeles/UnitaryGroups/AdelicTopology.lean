import ArtinConjecture.GaloisFields.Adeles.UnitaryGroups.DiscreteCocompact
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.QuadraticAdeleCocompact
open NumberField Matrix Set Topology MeasureTheory IsDedekindDomain ArtinGalois.UGrp ArtinGalois.QuasiSplitUnitaryReduction
open UnitaryWhittaker.Red (VanishesBelowDepth)
open UnitaryWhittaker.UnitaryCuspidalDecay (dl)
open UnitaryWhittaker.LatticeUnimodularity (depth_dl caU nilpotentCayleyTransform nilpotentCayleyTransform_mul_dl depth_nilpotentCayleyTransform_sub_linear depth_nilpotentCayleyTransform_sub_one nilpotentCayleyTransform_map continuous_nilpotentCayleyTransform HalfSkewProjection Qp_map_add dl_Qp_eq_neg Dp_Qp Qp_add_self_eq_of_dl_eq_neg halfSkewProjection_map continuous_Qp pd depth_pd Dp_pd' pd_skew pow_eq_zero_of_depth_one sub_mul_eq_linear_remainders mul_diag)
attribute [local instance] adelicUnitaryTopology borelAdelicGroup

variable {Kp : Type} [Field Kp] [NumberField Kp] {N : ℕ} {D : Datum Kp (Fin N)} (u : QuasiSplitBorel D) {wt : Fin N → ℤ}

def eM {R : Type} [CommRing R] [TopologicalSpace R] {a : R} {ι : Type} :
    Matrix ι ι (Q R a) ≃ₜ (ι → ι → R) × (ι → ι → R) where
  toFun M := (fun i j => (M i j).re, fun i j => (M i j).im)
  invFun p := Matrix.of fun i j => ⟨p.1 i j, p.2 i j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun i => continuous_pi fun j => continuous_re.comp (continuous_id.matrix_elem i j)).prodMk
    (continuous_pi fun i => continuous_pi fun j => continuous_im.comp (continuous_id.matrix_elem i j))
  continuous_invFun := continuous_matrix fun i j => cont_mk
    ((continuous_apply_apply i j).comp continuous_fst)
    ((continuous_apply_apply i j).comp continuous_snd)

theorem emb_ind : IsInducing (Subtype.val : UnitaryAdelicPoints₂ D → GL (Fin N) (AKd D.d)) := by
  refine ⟨?_⟩
  have e :=
    (Homeomorph.prodAssoc _ _ _).isInducing.comp
      (((eM (R := A Kp) (a := algebraMap Kp (A Kp) D.d) (ι := Fin N)).isInducing.prodMap
        (eM (R := A Kp) (a := algebraMap Kp (A Kp) D.d) (ι := Fin N)).isInducing).comp (SymplecticTransfer.gl_closedEmb (A := AKd D.d)).isInducing)
  rw [e.eq_induced, induced_compose]
  show TopologicalSpace.induced _ _ = _
  refine congrArg₂ TopologicalSpace.induced (funext fun g => ?_) ?_
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> rfl
  · rfl

theorem isClosed_GA : IsClosed (UnitaryAdelicPoints₂ D : Set (GL (Fin N) (AKd D.d))) :=
  isClosed_eq ((Units.continuous_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
    Units.continuous_val) continuous_const

theorem emb_cl : IsClosedEmbedding (Subtype.val : UnitaryAdelicPoints₂ D → GL (Fin N) (AKd D.d)) :=
  ⟨⟨emb_ind, Subtype.val_injective⟩, by rw [Subtype.range_coe_subtype]; exact isClosed_GA⟩

instance : T2Space (A Kp) := GT.San.Xi.symm.t2Space
instance : LocallyCompactSpace (A Kp) := inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing Kp × AutomorphicRepresentationsGL.FiniteAdeles₄ Kp))
instance : SecondCountableTopology (A Kp) := GT.San.Xi.secondCountableTopology

instance tgG : IsTopologicalGroup (UnitaryAdelicPoints₂ D) := emb_ind.topologicalGroup (UnitaryAdelicPoints₂ D).subtype
instance t2G : T2Space (UnitaryAdelicPoints₂ D) := emb_cl.isEmbedding.t2Space
instance lcG : LocallyCompactSpace (UnitaryAdelicPoints₂ D) := emb_cl.locallyCompactSpace
instance scG : SecondCountableTopology (UnitaryAdelicPoints₂ D) := by
  have : SecondCountableTopology (GL (Fin N) (AKd D.d)) := by
    have : SecondCountableTopology (Matrix (Fin N) (Fin N) (AKd D.d)) :=
      inferInstanceAs (SecondCountableTopology (Fin N → Fin N → AKd D.d))
    exact SymplecticTransfer.gl_closedEmb.isInducing.secondCountableTopology
  exact emb_ind.secondCountableTopology
instance borelSpaceGroup : BorelSpace (UnitaryAdelicPoints₂ D) := ⟨rfl⟩

theorem mat_cont : Continuous (mat D) := Units.continuous_val.comp emb_ind.continuous

instance countable_rationalPoints : Countable (ΓU D) := by
  have : Countable (Matrix (Fin N) (Fin N) (Q Kp D.d)) := inferInstanceAs (Countable (Fin N → Fin N → Q Kp D.d))
  have : Countable (GL (Fin N) (Q Kp D.d)) := Units.val_injective.countable
  exact (rat D).rangeRestrict_surjective.countable

theorem fin_inter {K : Set (UnitaryAdelicPoints₂ D)} (hK : IsCompact K) : (K ∩ (ΓU D : Set (UnitaryAdelicPoints₂ D))).Finite := by
  have hC : IsCompact (⋃ a, ⋃ b, (fun g => mat D g a b) '' K) :=
    isCompact_iUnion fun a => isCompact_iUnion fun b => hK.image (mat_cont.matrix_elem a b)
  have hf := fin_rat D.d hC
  have hM : {γ : UnitaryRationalPoints₃ D | rat D γ ∈ K}.Finite := by
    refine Set.Finite.of_finite_image (f := fun γ : UnitaryRationalPoints₃ D => γ.1.val)
      ((Set.Finite.pi fun _ : Fin N => Set.Finite.pi fun _ : Fin N => hf).subset ?_)
      fun x _ y _ e => Subtype.ext (Units.ext e)
    rintro _ ⟨γ, hγ, rfl⟩ a - b -
    exact Set.mem_iUnion₂.2 ⟨a, b, rat D γ, hγ, rfl⟩
  refine (hM.image (rat D)).subset ?_
  rintro _ ⟨hx, γ, rfl⟩
  exact ⟨γ, hx, rfl⟩

instance discΓ : DiscreteTopology (ΓU D) := SymplecticTransfer.disc_of_inter (S := (ΓU D : Set (UnitaryAdelicPoints₂ D))) fun _ hK => fin_inter hK

variable (hw : ∀ i, wt (u.τ i) = -wt i)

end ArtinGaloisProofs.QuadraticAdeleCocompact
