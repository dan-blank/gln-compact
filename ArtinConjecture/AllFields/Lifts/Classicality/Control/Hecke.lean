import ArtinConjecture.AllFields.Lifts.Classicality.Control.Levels
import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationStatement
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
open Top Top.InductionDescent₂ MonoidAlgebra MulAction
variable {K O : Type} [Field K] [NumberField K] [CommRing O] {N b : ℕ} {v : Pl K}

theorem invTranspose_invTranspose₁₁ (x : GL (Fin N) (Fv K v)) : it (it x) = x := rfl

theorem inv_it_dg_mul_tk_mem_maxCompact (i : Fin N) : (it (dg v i))⁻¹ * UnitaryTraceFormula.tk v N (i + 1) ∈ Loc.maxCompact (Fin N) (Fv K v) := by
  have u := Classical.epsilon_spec (Loc.exists_isUniformizer v)
  have e := le_antisymm (((SymplecticTransfer.norm_lt_one_iff ..).1 u.1).trans (SymplecticTransfer.norm_unif v).ge) (u.2 _ ((SymplecticTransfer.norm_lt_one_iff ..).2 (SymplecticTransfer.norm_unif v).le))
  rw [dg, map_inv, it_diag_eq_inv, inv_inv, show UnitaryTraceFormula.tk v N (i + 1) = Loc.diag fun j : Fin N => SymplecticTransfer.unif v ^ (if j.1 < i + 1 then 1 else 0 : ℤ) from Units.ext rfl,
    ← map_inv, ← map_mul, Loc.mem_maxCompact, ← map_inv, val_diag, val_diag]
  intro j l
  obtain rfl | ne := eq_or_ne j l
  · by_cases h : j ≤ i <;> simp [Loc.onSet, Nat.lt_succ_iff, h, e]
  · simp [ne]

section
variable {G : Type} [Group G] {J : Subgroup G}

theorem cos (g : G) {k} (h : k ∈ J) : (ArithmeticGroupCohomology.Level.triv O J).ideal.mkQ (single (g * k) 1) = (ArithmeticGroupCohomology.Level.triv O J).ideal.mkQ (single g 1) := by
  have : single k 1 - 1 ∈ (ArithmeticGroupCohomology.Level.triv O J).ideal := Ideal.subset_span ⟨⟨k, h⟩, rfl⟩
  exact (Submodule.Quotient.eq _).2 (by simpa [mul_sub] using Ideal.mul_mem_left _ (single g 1) this)

theorem mem_hecke {x} (h : ∀ k ∈ J, (ArithmeticGroupCohomology.Level.triv O J).ideal.mkQ (single k 1 * x) = (ArithmeticGroupCohomology.Level.triv O J).ideal.mkQ x) : x ∈ (ArithmeticGroupCohomology.Level.triv O J).hecke :=
  (Ideal.span_le (I := Submodule.comap (LinearMap.toSpanSingleton _ _ x) (ArithmeticGroupCohomology.Level.triv O J).ideal)).2 (Set.range_subset_iff.2 fun k => by
    change (single k.1 1 - 1) * x ∈ (ArithmeticGroupCohomology.Level.triv O J).ideal
    rw [sub_mul, one_mul]; exact (Submodule.Quotient.eq _).1 (h k k.2))

def tr (ι : O →+* ℂ) : MonoidAlgebra O G →+ MonoidAlgebra ℂ G := .mk' (fun x => mapRingHom G ι (IntegralWeightHeckeData.tr x)) (by simp [IntegralWeightHeckeData.tr, mapDomain_add])

theorem tr_single (ι : O →+* ℂ) (g : G) (a) : tr ι (single g a) = single g⁻¹ (ι a) := by simp [tr, IntegralWeightHeckeData.tr]

theorem tr_mul (ι : O →+* ℂ) (x y : MonoidAlgebra O G) : tr ι (x * y) = tr ι y * tr ι x := by
  induction x using MonoidAlgebra.induction_linear with
  | single g a => induction y using MonoidAlgebra.induction_linear <;> simp [*, tr_single, mul_add, add_mul, mul_comm a]
  | _ => simp [*, mul_add, add_mul]
end

variable {c : Chr K N O} {P : Pl K → Prop} {ι : O →+* ℂ} {a : (ArithmeticGroupCohomology.Level.triv ℂ (Lev N b c.S)).Act (MvPolynomial ({v // v ∉ c.S} × Fin N) ℂ)}

theorem loc_mem {J : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w))} {k} (h : k ∈ J v) : localToAdelicGL v k ∈ ArithmeticGroupCohomology.prodGL J := Subgroup.mem_iInf.2 fun w => by
  obtain rfl | ne := eq_or_ne w v
  exacts [by simpa [cmp_loc] using h, by simp [cmp_loc_ne ne]]

variable (sph : ∀ x : {v // v ∉ c.S} × Fin N,
  a.op (.X x) - ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin N)) (UnitaryTraceFormula.tk x.1.1 N (x.2 + 1)) ∈ (ArithmeticGroupCohomology.Level.triv ℂ (Lev N b c.S)).ideal)
include sph

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
