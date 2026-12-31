import ArtinConjecture.AllFields.CharacterSpaces.Limit.Basic
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.AllFields.CharacterSpaces.Lowering
import ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SheetModuleAgreement
open ArtinAllFields ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCoef p O]

theorem saturation_eq_saturation_swap {R : Type} [CommRing R] (I 𝔟 : Ideal R) : CyclicPatchedModules.sat I 𝔟 = AdicCompletionLimits.sat 𝔟 I := by
  have mono : Monotone fun m : ℕ => I.colon (𝔟 ^ m : Ideal R) := fun a b h =>
    Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right h)
  ext r
  rw [CyclicPatchedModules.sat, Submodule.mem_iSup_of_directed _ mono.directed_le]
  refine exists_congr fun k => ?_
  rw [Submodule.mem_colon]
  exact forall₂_congr fun b _ => by rw [smul_eq_mul, mul_comm]

theorem sat_uniform {R : Type} [CommRing R] [IsNoetherianRing R] (𝔟 J : Ideal R) :
    ∃ K : ℕ, 𝔟 ^ K * AdicCompletionLimits.sat 𝔟 J ≤ J := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (AdicCompletionLimits.sat 𝔟 J)
  have key : ∀ r ∈ s, ∃ k : ℕ, ∀ b ∈ 𝔟 ^ k, b * r ∈ J := fun r hr => hs.le (Submodule.subset_span hr)
  choose k hk using key
  refine ⟨s.attach.sup fun r => k r.1 r.2, Ideal.mul_le.2 fun b hb r hr => ?_⟩
  have : AdicCompletionLimits.sat 𝔟 J ≤ Submodule.comap (LinearMap.mulLeft R b) J := hs.ge.trans (Submodule.span_le.2 fun r hr => ?_)
  · exact this hr
  · exact hk r hr b (Ideal.pow_le_pow_right (Finset.le_sup (f := fun r : {x // x ∈ s} => k r.1 r.2) (Finset.mem_attach _ ⟨r, hr⟩)) hb)

variable {N : ℕ} {B : Type} [CommRing B] [IsCNL B] {δ : Pt O (S.Tor N) B}

theorem head_apply {k : ℕ} (t : S.Tor k) (i : Fin N) : EisensteinContinuation₃.head S k N t i = if h : i.1 < k then t ⟨i.1, h⟩ else 1 := rfl

theorem head_self : EisensteinContinuation₃.head S N N = .id (S.Tor N) := by
  ext t i
  exact (head_apply t i).trans (dif_pos i.2)

theorem flat_head {k : ℕ} (le : k ≤ N) (h : δ.Flat) : (δ.pull (EisensteinContinuation₃.head S k N)).Flat := by
  induction N, le using Nat.le_induction with
  | base => rwa [head_self, Pt.pull_id]
  | succ N le ih =>
    have : (EisensteinContinuation₃.head S k (N + 1)) = (S.trunc N).comp (EisensteinContinuation₃.head S k N) := by
      ext t i
      induction i using Fin.lastCases with
      | last => simp [ContinuousMonoidHom.comp_toFun, head_apply, Common.trunc_eq, Nat.not_lt.2 le]
      | cast i => simp [ContinuousMonoidHom.comp_toFun, head_apply, Common.trunc_eq]
    rw [this, ← Pt.pull_pull]
    exact ih (Common.flat_trunc h)

theorem exists_split : ∃ π : S.H →ₜ* S.H, (∀ a, IsOfFinOrder (a / π a)) ∧ ∀ a, IsOfFinOrder a → π a = 1 := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) S.H
  refine ⟨(⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩ : _ →ₜ* S.H).comp ((ContinuousMonoidHom.inr (CommGroup.torsion S.H) _).comp
    ((ContinuousMonoidHom.snd _ _).comp (⟨e.toMulEquiv.toMonoidHom, e.continuous⟩ : S.H →ₜ* _))), fun a => ?_, fun a ha => ?_⟩
  · change IsOfFinOrder (a / e.symm (1, (e a).2))
    have : a / e.symm (1, (e a).2) = ((e a).1 : S.H) := by
      rw [div_eq_iff_eq_mul, ← he, ← map_mul]
      simp
    rw [this]
    exact (e a).1.2
  · change e.symm (1, (e a).2) = 1
    have h2 : e a = ((⟨a, ha⟩ : CommGroup.torsion S.H), 1) := e.symm.injective (by simp [he])
    rw [h2]
    exact map_one _

end ArtinAllFieldsProofs.SheetModuleAgreement
