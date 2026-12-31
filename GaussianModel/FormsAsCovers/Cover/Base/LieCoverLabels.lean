import GaussianModel.FormsAsCovers.Period.Places.OrdinaryPrimes
import GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.ThetaProfileExamples
import GaussianModel.LanglandsGroup.PrimeLabels.Transfer
import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.ChebotarevCovers

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Grand FormsAsCovers.Period FormsAsCovers.Close FormsAsCovers.Graph.Base Filter Topology NumberField LanglandsGroupTheory
open Maass.Legs (Restricts)

variable {L : Lin} [World L] [Arith L] {Y Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {M : Integers.Cover (thetaCode L) Y}
  {n : ℕ} [HasField n] (abs : IsAbsolute W) (Λ : Labels W (Fld n))
include abs

variable [Graph.IsGauss (Fld n)] [Subsingleton (InfinitePlace (Fld n))] {Λ}

theorem group_eq_fixing (true : Λ.IsTrue (Fast.ordinary L n)) {Γ : Labels M (Fld n)} {q : flow Λ →ₜ* flow Γ} (r : Fast.IsRestriction q) :
    ∃ le : legField L n ≤ M.field, Γ.group = fixing le := by
  obtain ⟨f, r, e⟩ := r
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  have sub : Λ.group ≤ Γ.group.comap f.1 := fun z m => show f (Fast.incl Λ ⟨z, m⟩) ∈ Γ.group from e _ ▸ (q _).2
  have eq := sub.eq_of_not_lt fun l => (Subgroup.index_strictAnti l).ne ((Subgroup.index_comap_of_surjective _ r.surjective).trans (Γ.index.trans Λ.index.symm))
  have leg {ι : Type} [Finite ι] {X : L.Sub ι} := (Fast.legField_iff (X := X) abs true).1
  have le : legField L n ≤ M.field := fun _ _ _ m => W.galExt.intermediate (rich (thetaCode L).constants_le) M.le r.le (leg m).1 fun g k =>
    (leg m).2 g (eq.ge (show f g ∈ Γ.group from M.faithful (f g) ((r.pos_eq _).trans g.2) (fun _ _ _ m => (r.act_eq _ m).trans (k _ _ m)) ▸ one_mem _)) g.2
  refine ⟨le, SetLike.ext fun u => ?_⟩
  rw [← Y.real_mul_phase u, mul_mem_cancel_left (RayClassTheory.real_mem Γ.isOpen _), mul_mem_cancel_left (real_mem (isClopen_fixing le) _)]
  obtain ⟨g, k⟩ := r.surjective (Y.phase u)
  have z : Z.pos g = 0 := by rw [← r.pos_eq, k, Y.pos_phase]
  have iff {ι : Type} [Finite ι] {X : L.Sub ι} (m : legField L n X) : M.act (f g) X = Grand.frob L (Y.pos (f g)) X ↔ W.act g X = X := by
    rw [r.act_eq g (le m), r.pos_eq, z, (closedFlow L).zero (legField_le_closure L n m)]
  rw [← k]
  exact ⟨fun m _ _ _ l => (iff l).2 ((leg l).2 g (eq.ge m) z), fun m => sub <|
    Fast.mem_group (g := g) (Maass.Legs.factors (matrices L) (fun _ => by rw [thetaCode, Arith.primes_eq]) _) true (Fast.normal_group Λ) z
      fun 𝔭 t p ε q => (Fast.exists_zeros 𝔭 t p ε q).imp fun _ => .imp_right fun l => ⟨(leg l).1, (iff l).1 (m l)⟩⟩

end FormsAsCovers.Cover
