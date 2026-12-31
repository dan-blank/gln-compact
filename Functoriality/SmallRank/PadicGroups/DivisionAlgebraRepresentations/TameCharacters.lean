import Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.SupercuspidalConjugation
import Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.TameGenerator

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ} {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)}
theorem HasChar.iso (h : IsIsomorphicRep σ σ') {g a} (c : HasChar σ g a) : HasChar σ' g a := by
  obtain ⟨e, h⟩ := h
  simpa using c.tr (.refl _) (.refl ℂ) e.toAddEquiv (fun z y => e.map_smul z y)
    (.of_forall fun k y => (h k y).symm) (c := 1) (g' := g) fun y => by rw [one_smul]; exact (h g y).symm
theorem HasChar.tw {g a} (c : HasChar σ g a) (z : ℂ) : HasChar (σ.tw z) g ((‖g.val.det‖ : ℂ) ^ z * a) := by
  refine c.tr (σ' := σ.tw z) (.refl _) (.refl ℂ) (.refl σ.Y) (fun _ _ => rfl) ?_ fun _ => rfl
  filter_upwards [SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _)] with k hk y
  change (‖k.val.det‖ : ℂ) ^ z • σ.π k y = σ.π k y
  rw [SymplecticTransfer.norm_det_integralGLSubgroup hk]; simp
theorem HasChar.aut {s} (h : IsConjugateRep s σ σ') {g a} (c : HasChar σ g a) : HasChar σ' g (s a) := by
  obtain ⟨e, h1, h⟩ := h
  simpa using c.tr (.refl _) s e h1 (.of_forall fun k y => (h k y).symm) (c := 1) (g' := g)
    fun y => by rw [one_smul]; exact (h g y).symm
theorem HasChar.cc {ω} (h : IsLocalCentralCharacter σ ω) (u) {g a} (c : HasChar σ g a) :
    HasChar σ (Matrix.GeneralLinearGroup.scalar (Fin n) u * g) (ω u * a) :=
  c.tr (.refl _) (.refl ℂ) (.refl σ.Y) (fun _ _ => rfl) (.of_forall fun _ _ => rfl) fun y => by
    rw [map_mul, h u]; rfl
end

namespace LF
variable (A : LF) {x : Pt} {n : ℕ} {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) x.v)}
include A
theorem ch1 {φ : WeilDeligneTheory.Par x} {a s} (h : φ = {((a, 0), s)}) (g) : chP x φ g = a.1 g * nrm x.k x.P s g := by
  rw [parameterCharacter_eq_invariant A.w, Z1 h]; simp
theorem aut (H : HenniartGaloisEquivariance) (hn : 0 < n) (G : σ.Good) (h : ∃ a s, rec' x _ σ = {((a, 0), s)}) (s : ℂ ≃+* ℂ) :
    EssSq (cjR s σ) ∧ ∀ g ∈ LocalInertiaGroup x.k x.P, chP x (rec' x _ (cjR s σ)) g = s (chP x (rec' x _ σ) g) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have c := ((A.isRec x).sc _ _ this G).2 h
  have G' := good_aut (isConjugateRep_conjugate s σ) G
  obtain ⟨a, t, e⟩ := ((A.isRec x).sc _ _ this G').1 (supercuspidal_of_isConjugateRep (isConjugateRep_conjugate s σ) c)
  refine ⟨(A.ess hn).2 ⟨G', _, e⟩, fun g hg => ?_⟩
  simpa [A.parameterCharacter_rec_twist G, A.parameterCharacter_rec_twist G', nrm_I A.w x _ hg] using H x n s σ _ _ _ hn G c (isConjugateRep_conjugate s σ) rfl rfl g
end LF

end DefiniteUnitaryGroup
