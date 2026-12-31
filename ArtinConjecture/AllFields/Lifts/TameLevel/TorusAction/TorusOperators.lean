import ArtinConjecture.AllFields.Lifts.TameLevel.OrdinaryHomologyDefs
import ArtinConjecture.AllFields.Selmer.Obstruction.Main
import ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Cohomology
import ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ}
  {R Λ Λ' : Type} [CommRing R] [CommRing Λ] [CommRing Λ'] {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ' M']


def torAt (x : Pl K × Fin N) : StageAnnihilator.Tor K N := fun v i => if (v, i) = x then heckeUniformizer v else 1

theorem torusT_eq {x : Pl K × Fin N} (m : x.1 ∈ S) (f : GLa K N → M) : torusT x.1 x.2 f = fun g => f (g * StageAnnihilator.torusDiagonalEmbedding S (torAt x)⁻¹) := by
  suffices StageAnnihilator.torusDiagonalEmbedding S (torAt x) = localToAdelicGL x.1 (Loc.diag (Pi.mulSingle x.2 (heckeUniformizer x.1))) by ext; rw [torusT, map_inv, map_inv, this]
  refine gl_ext fun v => ?_
  obtain rfl | ne := eq_or_ne v x.1
  · rw [StageAnnihilator.cmpGL_dia_of_mem m, cmp_loc]; exact congrArg _ (funext fun i => by simp [torAt, Pi.mulSingle_apply, Prod.ext_iff])
  rw [cmp_loc_ne ne]
  by_cases h : v ∈ S
  · rw [StageAnnihilator.cmpGL_dia_of_mem h, show torAt x v = 1 from funext fun _ => if_neg fun e => ne (congrArg Prod.fst e), map_one]
  · exact StageAnnihilator.cmpGL_dia_of_notMem h _

theorem shift_mem {c : Chr K N Λ} {f} (hf : f ∈ c.ind M) (s) : (fun g => f (g * StageAnnihilator.torusDiagonalEmbedding c.S s)) ∈ c.ind M := by
  have cj {d s h t} (D : StageAnnihilator.IsBorelWithTorusPart c.S d s) (H : c.IsBorelAt h t) : c.IsBorelAt (d * h * d⁻¹) t := by
    have := isBorelAt_mul (isBorelAt_mul D (show StageAnnihilator.IsBorelWithTorusPart c.S h t from ⟨H.1, H.2, fun v m i => ⟨(H.3 v m i).1, trivial⟩⟩)) (isBorelAt_inv D)
    rw [mul_inv_cancel_comm s t] at this
    exact ⟨this.1, this.2, fun v m i => ⟨(this.3 v m i).1, (H.3 v m i).2⟩⟩
  obtain ⟨a, b, C, hC, d⟩ := hf
  refine ⟨a.comp_continuous (continuous_mul_const _), fun h t H g => by simpa [mul_assoc] using b _ t (cj (isBorelAt_inv (StageAnnihilator.borel_dia s)) H) (g * StageAnnihilator.torusDiagonalEmbedding c.S s), _,
    hC.image (continuous_mul_const (StageAnnihilator.torusDiagonalEmbedding c.S s)⁻¹), fun g ne => ?_⟩
  obtain ⟨h, t, H, m⟩ := d _ ne
  exact ⟨_, t, cj (StageAnnihilator.borel_dia s) H, _, m, by simp only [mul_assoc]⟩

def shiftEnd (c : Chr K N Λ) (s : StageAnnihilator.Tor K N) : End (c.rep M) :=
  Rep.ofHom ⟨(LinearMap.funLeft Λ M (· * StageAnnihilator.torusDiagonalEmbedding c.S s)).restrict (p := c.ind M) (q := c.ind M) fun _ h => shift_mem h s,
    fun _ => LinearMap.ext fun f => Subtype.ext (funext fun _ => congrArg f.1 (mul_assoc _ _ _).symm)⟩

theorem exists_torusHecke_algHom (c : Chr K N Λ) (M : Type) [AddCommGroup M] [Module Λ M] : ∃ a : MvPolynomial (Pl K × Fin N) Λ →ₐ[Λ] End (c.rep M), ∀ v i (f : c.ind M),
    (show c.ind M from (a (.X (v, i))).hom f).1 = if v ∈ c.S then torusT v i f.1 else hecke v i f.1 := by
  have mix (s) {v} (h : v ∉ c.S) (i) : shiftEnd c s * heckeEnd c M h i = heckeEnd c M h i * shiftEnd c s :=
    Rep.hom_ext (DFunLike.ext _ _ fun f : c.ind M => Subtype.ext (funext fun g =>
      show hecke v i f.1 (g * StageAnnihilator.torusDiagonalEmbedding c.S s) = hecke v i (fun g => f.1 (g * StageAnnihilator.torusDiagonalEmbedding c.S s)) g by simp only [hecke_eq_sum, mul_assoc, comm_loc (StageAnnihilator.cmpGL_dia_of_notMem h s)]))
  obtain ⟨a, ha⟩ := exists_algHom (Λ := Λ) (fun x : Pl K × Fin N => if h : x.1 ∈ c.S then shiftEnd c (torAt x)⁻¹ else heckeEnd c M h x.2) fun x y => by
    split_ifs with hx hy hy
    · exact Rep.hom_ext (DFunLike.ext _ _ fun f : c.ind M => Subtype.ext (funext fun g => congrArg f.1 (((Commute.all _ _).map (StageAnnihilator.torusDiagonalEmbedding c.S)).right_comm g)))
    · exact mix ..
    · exact (mix ..).symm
    · exact Rep.hom_ext (DFunLike.ext _ _ fun f : c.ind M => Subtype.ext (hecke_comm f.2 hx y.1 x.2 y.2))
  refine ⟨a, fun v i f => ?_⟩
  rw [ha]
  split_ifs with h
  exacts [(torusT_eq (x := (v, i)) h _).symm, rfl]

section
variable {c : Chr K N Λ} {c' : Chr K N Λ'} (T T' : MvPolynomial (Pl K × Fin N) Λ) (f : c.ind M)
def torusHeckeAction : c.ind M := (c.opT M T).hom f

theorem torusHeckeAction_eq : torusHeckeAction T f = ((exists_torusHecke_algHom c M).choose T).hom f := by rw [torusHeckeAction, Chr.opT, dif_pos (exists_torusHecke_algHom c M)]
theorem torusHeckeAction_mul : torusHeckeAction (T * T') f = torusHeckeAction T (torusHeckeAction T' f) := by simp only [torusHeckeAction_eq, map_mul]; rfl
end

end ArtinAllFields.Top.InductionDescent₂
