import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.PotentialAutomorphy
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL.La
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime] {F k : Fld} {c : G} {ι : Ql l ≃+* ℂ}
theorem cyclotomic_complexConjugation (h : IsCx c) : eps l c = -1 := by
  obtain ⟨φ, h⟩ := h
  have : ((cyclotomicCharacter Qb l c.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) = -1 := by
    refine (PadicInt.ext_of_toZModPow).1 fun m => ?_
    rw [cyclotomicCharacter.toZModPow, map_neg, map_one]
    symm
    refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
    have hz : (t : Qb) ^ l ^ m = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
    have l0 : l ^ m ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
    have : NeZero (l ^ m) := ⟨l0⟩
    have n1 : ‖φ t‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz, map_one]) l0
    obtain ⟨d, hd⟩ : l ^ m ∣ (-1 : ZMod (l ^ m)).val + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by simp)
    refine mul_right_cancel₀ t.ne_zero ?_
    rw [← pow_succ, hd, pow_mul, hz, one_pow]
    refine φ.injective ?_
    show φ (c t * t) = φ 1
    rw [map_mul, h, Complex.conj_mul', n1]; simp
  simp [eps, this]
structure Cx : Prop where
  W : WeilGroupTheorems
  gr : GlobRec
  B : Bas
  G0 : GlobP0
variable (X : Cx)
include X
theorem Cx.K : GaloisRepresentationFacts := galoisRepresentationFacts_of_weilGroupTheorems X.W X.B X.G0
variable (H : PolarizedGaloisRepExistenceWtDivFour)
include H
end AutomorphicRepresentationsGL.La
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL.La
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime] {F k : Fld} {c : G} {ι : Ql l ≃+* ℂ}
theorem norm_eps (g : G) : ‖eps l g‖ = 1 := by
  have b : ∀ g, ‖eps l g‖ ≤ 1 := fun g => let ⟨e, h, _⟩ := eps_res (l := l) g; h ▸ mem_padicClosureIntegers_iff_norm_le_one₂.1 e.2
  have := congrArg norm (GaloisComparison.eps_mul l g g⁻¹)
  rw [mul_inv_cancel, GaloisComparison.eps_one, norm_one, norm_mul] at this
  nlinarith [b g, b g⁻¹, norm_nonneg (eps l g), norm_nonneg (eps l g⁻¹)]
variable (X : Cx) (H : PolarizedGaloisRepExistenceWtDivFour)
include X H
end AutomorphicRepresentationsGL.La
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory La
variable {n l : ℕ} [Fact l.Prime]
section
variable {A : Type} [Field A] {H H' : Subgroup G} {r s : Rep n A}
theorem irr_iso (i : Iso H r s) (h : Irr H r) : Irr H s := fun V st => by
  obtain ⟨X, hX⟩ := i
  have := h (V.comap X.val.mulVecLin) fun g hg v hv => by
    have := st g hg _ hv
    rw [hX g hg] at this
    simpa [mulVec_mulVec, Matrix.mul_assoc] using this
  have sj : Function.Surjective X.val.mulVecLin := fun y => ⟨X⁻¹.val *ᵥ y, by simp [mulVec_mulVec]⟩
  rw [← Submodule.map_comap_eq_of_surjective sj V]
  exact this.imp (fun e => by rw [e, Submodule.map_bot]) fun e => by
    rw [e, Submodule.map_top, LinearMap.range_eq_top.2 sj]
end
end AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory La LocalLiftingRing
variable {n l : ℕ} [Fact l.Prime] {F k E₀ : Fld} {ι : Ql l ≃+* ℂ}
theorem tr_exp {E : Type} [Field E] [CharZero E] {A N : Mat n E} {s : E} (hN : IsNilpotent N)
    (h : A * N = s • (N * A)) (c : E) : (A * IsNilpotent.exp (c • N)).trace = A.trace := by
  have z : ∀ Y : Mat n E, Y * N = s • (N * Y) → (Y * N).trace = 0 := fun Y h => by
    have p : ∀ j : ℕ, Y ^ j * N = s ^ j • (N * Y ^ j) := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
          ← pow_succ, mul_assoc]
    have q : ∀ m : ℕ, ∃ t : E, (Y * N) ^ m = t • (N ^ m * Y ^ m) := fun m => by
      induction m with
      | zero => exact ⟨1, by simp⟩
      | succ m ih =>
        obtain ⟨t, ih⟩ := ih
        exact ⟨t * s ^ (m + 1), by
          rw [pow_succ, ih, smul_mul_assoc, mul_assoc, ← mul_assoc (Y ^ m), ← pow_succ, p, mul_smul_comm, smul_smul,
            ← mul_assoc, ← pow_succ]⟩
    obtain ⟨m, hm⟩ := hN
    obtain ⟨t, ht⟩ := q m
    exact (isNilpotent_trace_of_isNilpotent ⟨m, by rw [ht, hm]; simp⟩).eq_zero
  obtain ⟨m, hm⟩ := hN
  rw [IsNilpotent.exp_eq_sum (k := m + 1) (by rw [smul_pow, pow_succ N, hm]; simp), Finset.sum_range_succ', mul_add,
    trace_add, Finset.mul_sum, trace_sum, Finset.sum_eq_zero fun j _ => ?_]
  · simp
  · rw [mul_smul_comm, smul_pow, mul_smul_comm, trace_smul, trace_smul, pow_succ N, ← mul_assoc, z _ ?_]
    · simp
    · rw [mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, h, smul_mul_assoc, mul_assoc]
theorem tr_of_par {x : Pt} {r : Rep n (Ql l)} (nl : (l : Zb) ∉ x.P) (hr : IsRepQ x.D r) {w} (hw : w ∈ x.W) :
    ι (r w).val.trace = chP x (wdPar x ι fun g => (r g).val) w := by
  obtain ⟨c, e⟩ := (GaloisRepresentationBasics.wd_spec nl hr).awd.w ⟨w, hw⟩
  have := congrArg trace e
  rw [tr_exp (WeilDeligneRep₂.nil _) (WeilDeligneRep₂.rel _ _)] at this
  rw [wdPar, P.character_par]
  simp only at this
  rw [this]
  simp [ch, subgroupExtendByZero₃, hw, WeilDeligneRep₂.map, trace]
end AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
end
end
