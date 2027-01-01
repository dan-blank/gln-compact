import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import ArtinConjecture.SolubleLayers.Lagrangians.Identities
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import ArtinConjecture.SolubleLayers.TwistPolynomials.Characters
import ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
import ArtinConjecture.SolubleLayers.TwistPolynomials.Ramification
import ArtinConjecture.SolubleLayers.TwistPolynomials.TwistPolynomials.Coefficients
import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.AdditiveCharacters
namespace ArtinSoluble.G
open R Charts
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem A_comp (f : ι' → ι) (e) : C.A L χ (w ∘ f) e = part f (C.A L χ w e) := by
  funext J; simp only [A, part, Finset.coe_image, Set.image_comp]
theorem Reg.conj (r : C.Reg L χ) (hχ : C.IsChar L χ) {g} (hg : g ∈ D.K) (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (h : ∀ x ∈ L, χ' (g * x * g⁻¹) = χ x)
    (t : ∀ i, C.Through L χ (w i)) : C.Reg L χ' ∧ (∀ i, C.Through L χ' (g • w i)) ∧ C.A L χ' (fun i => g • w i) = C.A L χ w := by
  have y : Calc.Sym D L g 1 := ⟨r.1, fun x => ⟨fun k => by
    obtain ⟨_ | m, m0, hm⟩ := Char.exists_pow_mem L g
    · exact (m0 rfl).elim
    refine (Char.conj_iff hm x).1 ?_
    clear hm m0
    induction m with
    | zero => simpa using k
    | succ m ih => rw [pow_succ']; simpa [mul_assoc] using n _ ih, n x⟩, .inl ⟨hg, rfl⟩⟩
  have k : ∀ x ∈ L, χ' (g * x * g⁻¹) = χ x ^ (1 : ℤ) := by simpa using h
  have key := fun m (z : Fin m → Place p) => y.transport (w := z) k r hχ fun T hT hR _ => ⟨∅, isPrimeSet_empty _, nofun, by
    rw [Set.union_empty]
    intro T' ψ t e
    have : ψ.comp (Cl.conj (L := L.toSubgroup) (K := L.toSubgroup) g n fun w => (t.mem w).1) = .id _ := y.ext fun x hx =>
      (congrArg ψ (Cl.conj_cl _ _ (n x hx))).trans ((t.eq _ (n x hx)).trans (zpow_one _))
    rw [← C.I.conj e L r.1 g hg n T T' t.mem hT hR, Iwasawa.push_push, this, Iwasawa.push_id]⟩
  refine ⟨(key 0 Fin.elim0 nofun nofun).1, fun i => y.through k (t i), funext₂ fun e J => ?_⟩
  obtain ⟨m, z, rep⟩ := (isPrimeSet_primesOf L.toSubgroup ((J.finite_toSet.image w).image _)).exists_reps
  choose a aJ ha using fun i => Calc.mem_primesOf.1 (rep.mem i)
  have eq : ∀ g, Fld.NormalisesLimitField L g → ∀ χ, C.A L χ (fun i => g • w i) e J = C.A L χ (fun i => g • z i) e .univ := fun g n χ => by
    refine congrArg (fun J => Classical.epsilon (C.IsCoeff L e χ J)) (Set.ext fun v => ?_)
    rw [Calc.mem_primesOf, Calc.mem_primesOf]
    exact ⟨fun ⟨i, hi, h⟩ => (rep.surj _ (Calc.mem_primesOf.2 ⟨i, hi, Place.mem_prime_self _ _⟩)).imp fun j k => ⟨by simp, Fld.tr h (n.prime k)⟩,
      fun ⟨j, _, h⟩ => ⟨_, aJ j, Fld.tr h (n.prime (ha j))⟩⟩
  rw [eq g y.nm, (key m z (fun i j ⟨g, a, b⟩ => rep.inj i j g a b) fun i =>
    let ⟨x, hx, e⟩ := ha i; e ▸ (t _).smul r.1.le_K (.inl hχ) hx).2]
  simpa using (eq 1 (fun _ => by simp) χ).symm
end Ctx
end ArtinSoluble.G
