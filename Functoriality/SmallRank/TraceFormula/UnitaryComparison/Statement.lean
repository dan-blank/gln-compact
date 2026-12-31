import Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
import Functoriality.SmallRank.TraceFormula.UnitaryComparison.KernelTraces
import Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Gl
section av
variable {G H X Y : Type} [Group G] [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {U : Subgroup G} {g : G}

theorem finite_doubleCoset_of_compact_open [TopologicalSpace G] [IsTopologicalGroup G] (ho : IsOpen (U : Set G))
    (hc : IsCompact (U : Set G)) (g : G) : (dc U g).Finite := by
  have := QuotientGroup.discreteTopology ho
  have h : dc U g = (fun u => ((u * g : G) : G ⧸ U)) '' U := by
    ext c; simp [dc, eq_comm]
  rw [h]
  exact (hc.image (QuotientGroup.continuous_mk.comp (continuous_mul_const g))).finite_of_discrete
theorem exists_out_eq_of_mem_doubleCoset {c} (hc : c ∈ dc U g) : ∃ u ∈ U, ∃ v ∈ U, c.out = u * g * v := by
  obtain ⟨u, hu, rfl⟩ := hc
  obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul U (u * g)
  exact ⟨u, hu, v, v.2, e⟩
theorem doubleCoset_mul_mul {a b : G} (ha : a ∈ U) (hb : b ∈ U) : dc U (a * g * b) = dc U g := by
  ext c
  refine ⟨fun ⟨u, hu, e⟩ => ⟨u * a, mul_mem hu ha, e.trans ?_⟩,
    fun ⟨u, hu, e⟩ => ⟨u * a⁻¹, mul_mem hu (inv_mem ha), e.trans ?_⟩⟩ <;>
  · rw [QuotientGroup.eq]; simp [mul_assoc, hb]
theorem doubleCosetAverage_congr_on {F F' : G → X} (h : ∀ u ∈ U, ∀ v ∈ U, F (u * g * v) = F' (u * g * v)) :
    av U g F = av U g F' := by
  rw [av, av, finsum_mem_congr rfl fun c hc => ?_]
  obtain ⟨u, hu, v, hv, e⟩ := exists_out_eq_of_mem_doubleCoset hc
  rw [e, h u hu v hv]
theorem linearMap_doubleCosetAverage (hf : (dc U g).Finite) (L : X →ₗ[ℂ] Y) (F : G → X) :
    L (av U g F) = av U g fun x => L (F x) := by
  rw [av, av, map_smul, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
theorem doubleCosetAverage_const_eq (hf : (dc U g).Finite) (x : X) : av U g (fun _ => x) = x := by
  have : (dc U g).ncard ≠ 0 := ((Set.ncard_pos hf).2 ⟨_, 1, one_mem _, rfl⟩).ne'
  rw [av, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hf,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 this), one_smul]
variable {ρ : Representation ℂ G X}
theorem rinv {y : X} (hy : ∀ u ∈ U, ρ u y = y) : ∀ x, ∀ u ∈ U, ρ (x * u) y = ρ x y := fun x u hu => by
  rw [map_mul, Module.End.mul_apply, hy u hu]
theorem invariant_map_doubleCosetAverage (hf : (dc U g).Finite) (L : X →ₗ[ℂ] Y) (hL : ∀ u ∈ U, ∀ x, L (ρ u x) = L x) {y : X}
    (hy : ∀ u ∈ U, ρ u y = y) : L (av U g fun x => ρ x y) = L (ρ g y) := by
  rw [linearMap_doubleCosetAverage hf, ← doubleCosetAverage_const_eq hf (L (ρ g y))]
  exact doubleCosetAverage_congr_on fun u hu v hv => by rw [rinv hy _ v hv, map_mul, Module.End.mul_apply, hL u hu]
end av

section iso
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
def HeckeActsByScalar (ρ : Rp G) (K : Subgroup G) (g : G) (t : ℂ) : Prop :=
  ∀ y, (∀ u ∈ K, ρ.π u y = y) → av K g (fun x => ρ.π x y) = t • y
theorem HeckeActsByScalar.iso (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) {ρ ρ' : Rp G} (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {g t}
    (h : HeckeActsByScalar ρ K g t) : HeckeActsByScalar ρ' K g t := fun y hy => by
  obtain ⟨e, he⟩ := e
  obtain ⟨y, rfl⟩ := e.surjective y
  have := congrArg e (h y fun u hu => e.injective (by rw [he, hy u hu]))
  rw [map_smul] at this
  rw [← this]
  exact ((linearMap_doubleCosetAverage (finite_doubleCoset_of_compact_open ho hc g) e.toLinearMap _).trans (congrArg _ (funext fun x => he x y))).symm
end iso

end UnitaryTraceComparison.Gl
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison

theorem Seq.Van.congr {G : Type} [Group G] {s : Seq G} {U : Subgroup G} {T T' : (G → ℂ) → ℂ} {f} (P : (G → ℂ) → Prop)
    (hf : P f) (hP : ∀ m g, P g → P (s.A U m g)) {c : ℂ} (h : ∀ g, P g → T g = c * T' g) (v : s.Van U T' f) :
    s.Van U T f := by
  obtain ⟨t, a, b⟩ := v
  refine ⟨fun m => c * t m, fun m => ((a m).const_mul c).congr fun r => (h _ ?_).symm, by simpa using b.const_mul c⟩
  induction r with
  | zero => exact hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact hP _ _ ih

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)

theorem IsAdmissibleType.erase {κ : Type} [Fintype κ] [DecidableEq κ] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ} {L : Lev E}
    (h : IsAdmissibleType Z L τ) {w} (hw : conjPlace E w = w) : IsAdmissibleType Z (L.erase w hw) τ := ⟨h.1, fun u hu => by
  obtain ⟨a, h1, h2⟩ := Z.H.dec {w} (by rintro _ rfl; exact hw) u
  have e : τ a = 1 := h.1 a fun v hv => h2 v fun e => Z.nS hw (e ▸ hv)
  have : τ (u * a⁻¹) = 1 := h.2 _ (Subgroup.mem_iInf.2 fun v => by
    by_cases e : v = w
    · subst e; rw [Subgroup.mem_comap, map_mul, map_inv, h1 v rfl, mul_inv_cancel]; exact one_mem _
    · have := Subgroup.mem_iInf.1 hu v
      rw [Subgroup.mem_comap, map_mul, map_inv, h2 v e, inv_one, mul_one]
      simpa [LocalCongruenceUnits, Lev.erase, Function.update_of_ne e] using this)
  rw [← inv_mul_cancel_right u a, map_mul, this, e, one_mul]⟩
theorem IsAdmissibleHeckeSequence.erase {L : Lev E} {hf w s} (h : IsAdmissibleHeckeSequence (B := B) (C := C) L hf (S := S) w s) {u} (hu : conjPlace E u = u) :
    IsAdmissibleHeckeSequence (L.erase u hu) hf (S := S) w s := fun i => ⟨(h i).1, (h i).2.1, by
  by_cases e : w i = u <;> simp [Lev.erase, e, Function.update_of_ne, (h i).2.2.1], (h i).2.2.2⟩

end

end UnitaryTraceComparison
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)
theorem OccursIn.iso {G H : Type} [Group G] [TopologicalSpace G] [Group H] {X X' : SymplecticTransfer.URep G} {i : G → H} {V nrm}
    (h : OccursIn X' i V nrm) (e : X.E ≃ₗᵢ[ℂ] X'.E) (he : ∀ g x, e (X.ρ g x) = X'.ρ g (e x)) : OccursIn X i V nrm := by
  obtain ⟨X₀, j, a, b⟩ := h
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 a
  refine ⟨X₀.comap e.toLinearEquiv.toLinearMap, j ∘ₗ e.toLinearEquiv.toLinearMap,
    (Submodule.ne_bot_iff _).2 ⟨e.symm y, by simpa using hy, by simpa using y0⟩, fun x hx => ?_⟩
  obtain ⟨b1, b2, b3⟩ := b (e x) hx
  refine ⟨b1, b2.trans (by simp), fun g => ⟨?_, ?_⟩⟩
  · change e (X.ρ g x) ∈ X₀; rw [he]; exact (b3 g).1
  · change j (e (X.ρ g x)) = _; rw [he]; exact (b3 g).2
end

end UnitaryTraceComparison
end
end
