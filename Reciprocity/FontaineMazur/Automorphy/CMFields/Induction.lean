import Reciprocity.FontaineMazur.Automorphy.CMFields.Twist
import Reciprocity.FontaineMazur.Automorphy.CMFields.Hypotheses
import Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Mackey

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

section

open SymmetricPowerDeduction.Loc

variable {x : WeilDeligneTheory.Pt} {ψ : WeilDeligneTheory.Par x}

theorem parameterTrace_of_unramified (unr : Unr ψ) {g : CharactersWithLocalConditions.G} (mem : g ∈ x.W) {d : ℕ} (deg : WeilDeligneTheory.deg x.k x.P g = -d) :
    WeilDeligneTheory.chP x ψ g = ((sat ψ).map (· ^ d)).sum := by
  rw [WeilDeligneTheory.chP, Pi.multiset_sum_apply, sat, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun (a : WeilDeligneTheory.IrrF x × ℝ) ha => ?_)
  obtain ⟨zero, unr⟩ : a.1.2 = 0 ∧ WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 := unr a ha
  change a.1.1.1 g * WeilDeligneTheory.seg x a.1.2 a.2 g = (a.1.1.1 (WeilDeligneTheory.Phi _ _) * ((x.q : ℝ) : ℂ) ^ (-(a.2 : ℂ))) ^ d
  rw [unr.val WeilDeligneTheory.weil _ mem, mul_pow, ← Complex.cpow_nat_mul]
  simp [zero, WeilDeligneTheory.seg, WeilDeligneTheory.nrm, deg]

theorem tempered_of_unramified (unr : Unr ψ) (unit : ∀ z ∈ sat ψ, ‖z‖ = 1) : IsTemperedParameter₂ ψ := fun (a : WeilDeligneTheory.IrrF x × ℝ) ha => by
  obtain ⟨-, unr⟩ : a.1.2 = 0 ∧ WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 := unr a ha
  have q := (WeilDeligneTheory.weil.phi x).2.2.1
  have one : ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P) * (x.q : ℂ) ^ (-(a.2 : ℂ))‖ = 1 := unit _ (Multiset.mem_map_of_mem _ ha)
  rw [norm_mul, unr.norm WeilDeligneTheory.weil _, one_mul, Complex.norm_natCast_cpow_of_pos q.pos, ← Real.rpow_zero x.q,
    Real.rpow_right_inj (mod_cast q.pos) (mod_cast q.ne')] at one
  simpa using one

end

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F}

theorem Carries.isFrobeniusOver {p x} {v : Place F} (h : Carries p x v) {φ : (chosen p).group} (deg : HasDegree 1 φ) :
    IsFrobeniusOver v (x⁻¹ * φ.val * x : CharactersWithLocalConditions.G) := by
  refine ⟨_, (WeilDeligneTheory.ptV F v).max, ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩, fun a => (Ideal.smul_mem_pointwise_smul_iff (a := x)).1 ?_⟩
  rw [← h, h.residueChar_eq]
  simpa [smul_sub, mul_smul] using deg (x • a)

variable [Correspondence]

theorem unramified_of_hasSatake {v : Place F} {Y : Multiset ℂ} (h : Equations.HasSatake v π.1.2 Y) :
    SymmetricPowerDeduction.Loc.Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) ∧ SymmetricPowerDeduction.Loc.sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) = Y := by
  obtain ⟨α, h, rfl⟩ := h
  exact AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP Correspondence.supercuspidal) (x := WeilDeligneTheory.ptV F v) (LocalCoefficients.locF_holds _ _ π.1.2 v).1.1 h

end FontaineMazurTheory.Automorphy.CMFields
