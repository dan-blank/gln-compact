import ArtinConjecture.AllFields.Lifts.LiftingRing.SetDefs
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.AllFields.Lifts.LiftingRing.CompleteNoetherian
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
open Gal.Univ (ext_coord map_comp map_o o_mem eq_bot_of_le_sq ev_mem poly_mem integral_of_nil proj oIdeal oIdeal_le oIdeal_map der_fg toDer not_wild)
open Nil
variable {P : GPt F n R}

theorem IsLocLift.map [IsLocalRing R] [IsLocalRing R'] (h : IsLocLift b S P) (f : R →+* R') [IsLocalHom f] :
    IsLocLift b S (P.map f) :=
  ⟨h.1.map' f (IsCont.jacobson_le f) f fun _ => rfl, map_natCast f p ▸ map_nonunit f _ h.2, fun c => by
    rw [GPt.coord_map, ← map_o f, ← map_sub]; exact map_nonunit f _ (h.3 c)⟩

instance isCNL_liftingRing : IsCNL (𝒴 n b S) := by
  obtain ⟨⟨_, c, -, -⟩, m⟩ := good n b S
  have := isLocalRing_of_isAdicComplete_maximal (oIdeal b.frame (universalLift n b S))
  rw [eq_maximalIdeal m] at c
  exact {}

variable (n b S) in
theorem oIdeal_universalLift : oIdeal b.frame (universalLift n b S) = maximalIdeal _ := eq_maximalIdeal (good n b S).2

instance resFin_𝒴 : ResFin p (𝒴 n b S) := by
  refine ⟨.of_surjective (fun a : Fin p => Ideal.Quotient.mk _ (a.1 : 𝒴 n b S)) ?_, (oIdeal_le.1 (oIdeal_universalLift n b S).le).1⟩
  rintro ⟨y⟩
  exact ((good n b S).1.nat y).imp fun a h => (Ideal.Quotient.eq.2 (by rwa [ringJacobson_eq_maximalIdeal, ← oIdeal_universalLift])).symm

instance pComplete_𝒴 : PComplete p (𝒴 n b S) := .of_mem (maximalIdeal _) (ResFin.p_mem p _)
instance isFFinite_𝒴 : FFinite p (𝒴 n b S) := Univ.isFFinite p _

theorem 𝒴.exists_int (y : 𝒴 n b S) : ∃ a : ℤ, y - a ∈ maximalIdeal (𝒴 n b S) :=
  let ⟨a, h⟩ := (good n b S).1.nat y; ⟨a.1, by rwa [Int.cast_natCast, ← oIdeal_universalLift]⟩

variable (n b S) in
theorem isLocLift_universalLift : IsLocLift b S (universalLift n b S) := by
  have sep := (good n b S).1.sep
  have o := oIdeal_le.1 (oIdeal_universalLift n b S).le
  let ι := {K : Ideal (𝒴 n b S) // IsNilLift b S ((universalLift n b S).map (Ideal.Quotient.mk K))}
  refine ⟨pt_of_sep (fun K : ι => Ideal.Quotient.mk K.1) (fun x y e => sub_eq_zero.1 (sep _ fun K N => Ideal.Quotient.eq.1 (e ⟨K, N⟩)))
    (fun K => K.2.1) fun u c => isCont_self_iff.2 fun m g => ?_, o.1, o.2⟩
  obtain ⟨K, l⟩ := chevalley (fun K : ι => K.1) (fun K L => ⟨⟨K.1 ⊓ L.1, nil_quot (fun i : Bool => Ideal.Quotient.mk (cond i L K).1) _
    (fun x => by simp only [Ideal.Quotient.eq_zero_iff_mem]; simp) fun i => (cond i L K).2⟩, inf_le_left, inf_le_right⟩)
    (eq_bot_iff.2 fun y h => sep y fun K N => (Submodule.mem_iInf _).1 h ⟨K, N⟩) m
  exact ((isCont_int_iff.1 (c K)).eventually_eq g).mono fun _ e => l (Ideal.Quotient.eq.1 e)

theorem low_surjective (h : S ≤ T) : Function.Surjective (low n b h) := by
  have e : (maximalIdeal _).map (low n b h) = maximalIdeal _ := by simp only [← oIdeal_universalLift, oIdeal_map, universalLift_map_low]
  have : IsHausdorff ((maximalIdeal _).map (low n b h)) (𝒴 n b S) := by rw [e]; infer_instance
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal _) _ ?_
  rintro ⟨y⟩
  obtain ⟨a, m⟩ := 𝒴.exists_int y
  exact ⟨a, (Ideal.Quotient.eq.2 (by rwa [e, map_intCast])).symm⟩

instance isLocalHom_low (l : S ≤ T) : IsLocalHom (low n b l) := .of_surjective _ (low_surjective l)

theorem isLift_pt (f : 𝒴 n b S →+* R) : letI := f.toAlgebra; IsLift b S (𝒴 n b S) (pt f) :=
  letI := f.toAlgebra; (isLocLift_universalLift n b S).1.map (Algebra.ofId _ R)

end ArtinAllFields.GaloisLifts.LiftingRing
