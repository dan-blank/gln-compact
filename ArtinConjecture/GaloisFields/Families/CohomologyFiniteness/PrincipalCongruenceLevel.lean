import Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
import ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.ArithmeticGroupFiniteComplex
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ gl_ext continuous_localComponent₂ eventually_localComponent_mem_integral₂ Kf_compact)
section glob
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem mem_prodGL {J : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w))} {x : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)} :
    x ∈ ArithmeticGroupCohomology.prodGL J ↔ ∀ w, cp w x ∈ J w := Subgroup.mem_iInf

open scoped Classical in
def PrincipalCongruenceLocalLevel (p : Finset (Pl K) × ℕ) (v : Pl K) : Subgroup (GL (Fin N) (Fv K v)) :=
  if v ∈ p.1 then SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin N) p.2 else SymplecticTransfer.IntegralGLSubgroup v (Fin N)

theorem principalCongruenceLocalLevel_le (p : Finset (Pl K) × ℕ) (v : Pl K) : PrincipalCongruenceLocalLevel (N := N) p v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
  unfold PrincipalCongruenceLocalLevel; split_ifs
  · exact fun g hg => (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg).1
  · exact le_rfl

theorem principalCongruenceLocalLevel_isLevel (p : Finset (Pl K) × ℕ) : ArithmeticGroupCohomology.IsLev (PrincipalCongruenceLocalLevel (N := N) p) := by
  refine ⟨fun v => ⟨?_, principalCongruenceLocalLevel_le p v⟩, p.1.finite_toSet.subset fun v hv => by_contra fun h => hv (if_neg h)⟩
  unfold PrincipalCongruenceLocalLevel; split_ifs
  · exact SymplecticTransfer.principalCongruenceSubgroupGL_open _
  · exact SymplecticTransfer.integralGLSubgroup_open

theorem principalCongruenceSubgroupGL_inter (v : Pl K) (y : GL (Fin N) (Fv K v)) (h : ∀ m, y ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin N) m) : y = 1 := by
  by_contra hy
  have ho : ({y}ᶜ : Set (GL (Fin N) (Fv K v))) ∈ 𝓝 1 :=
    isOpen_compl_singleton.mem_nhds (fun e => hy (Set.mem_singleton_iff.1 e).symm)
  obtain ⟨m, -, hm⟩ := SymplecticTransfer.principalCongruenceSubgroupGL_basis.mem_iff.1 ho
  exact hm (h m) rfl

theorem open_lev (V : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) (hV : IsOpen (V : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))) :
    ∃ J : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w)), ArithmeticGroupCohomology.IsLev J ∧ ArithmeticGroupCohomology.prodGL J ≤ V := by
  classical
  have hdir : Directed (· ⊇ ·) fun p : Finset (Pl K) × ℕ => (ArithmeticGroupCohomology.prodGL (PrincipalCongruenceLocalLevel (N := N) p) : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) := by
    intro p q
    refine ⟨(p.1 ∪ q.1, max p.2 q.2), ?_, ?_⟩ <;>
    · intro x hx
      rw [SetLike.mem_coe, mem_prodGL] at hx ⊢
      intro w
      have hw := hx w
      unfold PrincipalCongruenceLocalLevel at hw ⊢
      split_ifs at hw ⊢ with h1 h2
      · exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) hw
      · exact absurd (Finset.mem_union.2 (by tauto)) h2
      · exact (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hw).1
      · exact hw
  have hcpt : ∀ p : Finset (Pl K) × ℕ, IsCompact (ArithmeticGroupCohomology.prodGL (PrincipalCongruenceLocalLevel (N := N) p) : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) := by
    intro p
    refine Kf_compact.of_isClosed_subset
      ((ArithmeticGroupCohomology.prodGL (PrincipalCongruenceLocalLevel (N := N) p)).isClosed_of_isOpen (ModularityOverCMFields.PGLTwoReductionCM.prodGL_open (principalCongruenceLocalLevel_isLevel p))) fun x hx => ?_
    rw [SetLike.mem_coe, mem_prodGL] at hx
    exact mem_Kf.2 fun w => principalCongruenceLocalLevel_le p w (hx w)
  obtain ⟨p, hp⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact hdir hcpt (U := (V : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))) (by
    intro x hx
    have h1 : x = 1 := by
      refine gl_ext fun w => ?_
      rw [map_one]
      refine principalCongruenceSubgroupGL_inter w _ fun m => ?_
      have := Set.mem_iInter.1 hx ({w}, m)
      rw [SetLike.mem_coe, mem_prodGL] at this
      have hw := this w
      unfold PrincipalCongruenceLocalLevel at hw
      rwa [if_pos (Finset.mem_singleton_self w)] at hw
    rw [h1]; exact hV.mem_nhds V.one_mem)
  exact ⟨PrincipalCongruenceLocalLevel p, principalCongruenceLocalLevel_isLevel p, hp⟩

end glob
end ArtinGaloisProofs.ArithmeticGroupFiniteComplex
